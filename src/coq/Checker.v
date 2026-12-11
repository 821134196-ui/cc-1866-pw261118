(* -*- coding: utf-8 -*-
   Checker.v — 证书核验器及其健全性定理（第二部分）

   设计：生产者（抽取后的 OCaml 程序）可以给出三类结论，
   但结论是否成立完全由本文件中的布尔核验器独立判定：
     * VOk plan       —— 安装顺序 + 每个同名套件选定的整数版本
     * VConflict cert —— 两条互斥钉版约束（指向实际约束，不删除任何约束）
     * VCycle cert    —— 依赖有向图中的一个有向环（同样不删边）

   核验器只使用 AVL 有限映射/集合，复杂度 O((E+P) log V)，
   适配十万依赖边规模。 *)

Require Import PkgMerge.Model.
Require Import Coq.FSets.FMapAVL.
Require Import Coq.FSets.FMapFacts.
Require Import Coq.FSets.FSetAVL.
Require Import Coq.FSets.FSetFacts.
Require Import Coq.FSets.FSetProperties.
Require Import Coq.Bool.Bool.
Require Import Coq.Arith.PeanoNat.

Import ListNotations.
Open Scope nat_scope.

Module NMap := FMapAVL.Make NatOT.
Module NMapFacts := FMapFacts.Facts NMap.
Module NMapProps := FMapFacts.Properties NMap.
Module NSet := FSetAVL.Make NatOT.
Module NSetFacts := FSetFacts.Facts NSet.
Module NSetProps := FSetProperties.Properties NSet.

(** nat 有序对上的 OrderedType，用于边集合。 *)
Module PairOT <: OrderedType.
  Definition t := (nat * nat)%type.
  Definition eq := @eq (nat * nat).
  Definition lt (p q : nat * nat) : Prop :=
    Nat.lt (fst p) (fst q) \/
    (fst p = fst q /\ Nat.lt (snd p) (snd q)).

  Lemma eq_refl : forall x : t, eq x x. Proof. reflexivity. Qed.
  Lemma eq_sym : forall x y : t, eq x y -> eq y x.
  Proof. intros x y H; symmetry; exact H. Qed.
  Lemma eq_trans : forall x y z : t, eq x y -> eq y z -> eq x z.
  Proof. intros x y z H1 H2; etransitivity; eassumption. Qed.
  Lemma lt_trans : forall x y z : t, lt x y -> lt y z -> lt x z.
  Proof.
    intros x y z Hxy Hyz.
    destruct Hxy as [Hl1 | [He1 Hl2]].
    - destruct Hyz as [Hr1 | [He2 Hr2]].
      + left. exact (Nat.lt_trans _ _ _ Hl1 Hr1).
      + left. rewrite <- He2. exact Hl1.
    - destruct Hyz as [Hr1 | [He2 Hr2]].
      + left. rewrite He1. exact Hr1.
      + right. split.
        * transitivity (fst y); [exact He1 | exact He2].
        * exact (Nat.lt_trans _ _ _ Hl2 Hr2).
  Qed.
  Lemma lt_not_eq : forall x y : t, lt x y -> ~ eq x y.
  Proof.
    intros x y Hl He.
    destruct Hl as [H | [_ H]].
    - inversion He; subst. exact (Nat.lt_irrefl _ H).
    - inversion He; subst. exact (Nat.lt_irrefl _ H).
  Qed.
  Definition compare (x y : nat * nat) : Compare lt eq x y.
  Proof.
    case_eq (Nat.compare (fst x) (fst y)); intro E.
    - case_eq (Nat.compare (snd x) (snd y)); intro E2.
      + apply EQ. apply Nat.compare_eq_iff in E2.
        apply Nat.compare_eq_iff in E.
        destruct x as (a, b), y as (c, d); simpl in *; subst; reflexivity.
      + apply LT. right. split; [apply Nat.compare_eq_iff; exact E |].
        apply Nat.compare_lt_iff. exact E2.
      + apply GT. right. split;
          [symmetry; apply Nat.compare_eq_iff; exact E |].
        apply Nat.compare_gt_iff. exact E2.
    - apply LT. left. apply Nat.compare_lt_iff. exact E.
    - apply GT. left. apply Nat.compare_gt_iff. exact E.
  Defined.
  Definition eq_dec (x y : nat * nat) : {eq x y} + {~ eq x y}.
  Proof.
    destruct x as (a, b), y as (c, d).
    destruct (Nat.eq_dec a c) as [Hac | Hac].
    - destruct (Nat.eq_dec b d) as [Hbd | Hbd].
      + left. subst. reflexivity.
      + right. intro H. inversion H. contradiction.
    - right. intro H. inversion H. contradiction.
  Defined.
  Global Instance eq_equiv : Equivalence eq.
  Proof. constructor; [exact eq_refl | exact eq_sym | exact eq_trans]. Qed.
  Global Instance lt_strorder : StrictOrder lt.
  Proof.
    constructor.
    - intros x Hx. destruct Hx as [H | [_ H]];
        exact (Nat.lt_irrefl _ H).
    - exact lt_trans.
  Qed.
End PairOT.

Module ESet := FSetAVL.Make PairOT.
Module ESetFacts := FSetFacts.Facts ESet.
Module ESetProps := FSetProperties.Properties ESet.

(* ================================================================== *)
(* 证书数据类型                                                        *)
(* ================================================================== *)

(** 成功证书：一个安装顺序，以及每个套件名选定的一个版本。 *)
Record plan : Set :=
  { order   : list name;
    ver_assign : list (name * version) }.

(** 失败证书（版本冲突）：两条指向同一 target、区间互不相交的钉版约束。
    origin 字段仅标注来源清单（0 = 第一份，1 = 第二份），核验不依赖它。 *)
Record conflict_cert : Set :=
  { cf_p1 : pin; cf_p2 : pin;
    cf_origin1 : nat; cf_origin2 : nat }.

(** 失败证书（环）：start 出发经 rest 回到 start 的一条有向闭链。 *)
Record cycle_cert : Set :=
  { cyc_start : name; cyc_rest : list name }.

Inductive verdict : Set :=
  | VOk (p : plan)
  | VConflict (c : conflict_cert)
  | VCycle (c : cycle_cert).

(* ================================================================== *)
(* 通用辅助                                                            *)
(* ================================================================== *)

Fixpoint index (n : name) (o : list name) (acc : nat) : nat :=
  match o with
  | [] => 0
  | x :: xs => if Nat.eqb x n then acc else index n xs (S acc)
  end.
Definition index0 (n : name) (o : list name) : nat := index n o 0.

(** 名字列表无重复：转成集合后比较基数与长度，O(n log n)。 *)
Fixpoint set_of (ns : list name) : NSet.t :=
  match ns with
  | [] => NSet.empty
  | n :: rest => NSet.add n (set_of rest)
  end.

Definition distinctb (ns : list name) : bool :=
  NSet.cardinal (set_of ns) =? length ns.

Lemma set_of_iff : forall ns n,
  NSet.In n (set_of ns) <-> In n ns.
Proof.
  induction ns as [| x xs IH]; intro n; simpl.
  - split; [apply NSet.empty_1 | tauto].
  - split.
    + intro H. destruct (Nat.eq_dec n x) as [He | Hne].
      * left. symmetry. exact He.
      * right. apply NSet.add_3 with (x := x) in H;
          [| intro Hc; exact (Hne (eq_sym Hc))].
        apply IH. exact H.
    + intros [He | H].
      * subst. apply NSet.add_1. reflexivity.
      * apply IH in H. apply NSet.add_2 with (x := x). exact H.
Qed.

Lemma cardinal_le_length : forall ns,
  NSet.cardinal (set_of ns) <= length ns.
Proof.
  induction ns as [| x xs IH]; simpl.
  - assert (He : NSet.cardinal NSet.empty = 0).
    { apply NSetProps.cardinal_Empty. exact NSet.empty_1. }
    rewrite He. reflexivity.
  - destruct (NSet.mem x (set_of xs)) eqn:Hm.
    + apply NSetFacts.mem_iff in Hm.
      rewrite NSetProps.Equal_cardinal with (s' := set_of xs)
          (s := NSet.add x (set_of xs));
        [| apply NSetProps.add_equal; exact Hm].
      apply le_S. exact IH.
    + apply NSetFacts.not_mem_iff in Hm.
      rewrite NSetProps.cardinal_2 with (s := set_of xs)
          (s' := NSet.add x (set_of xs)) (x := x);
        [| exact Hm | apply NSetProps.Add_add].
      apply le_n_S. exact IH.
Qed.

Lemma distinctb_sound : forall ns,
  distinctb ns = true -> NoDup ns.
Proof.
  induction ns as [| x xs IH]; intro H.
  - constructor.
  - unfold distinctb in H. simpl in H. apply Nat.eqb_eq in H.
    destruct (NSet.mem x (set_of xs)) eqn:Hm.
    + apply NSetFacts.mem_iff in Hm.
      assert (Heq : NSet.cardinal (NSet.add x (set_of xs)) =
                    NSet.cardinal (set_of xs)).
      { apply NSetProps.Equal_cardinal.
        apply NSetProps.add_equal. exact Hm. }
      rewrite Heq in H.
      assert (Hcl : NSet.cardinal (set_of xs) <= length xs)
        by apply cardinal_le_length.
      rewrite H in Hcl.
      apply Nat.nle_succ_diag_l in Hcl. contradiction.
    + apply NSetFacts.not_mem_iff in Hm.
      rewrite NSetProps.cardinal_2 with (s := set_of xs)
          (s' := NSet.add x (set_of xs)) (x := x) in H;
        [| exact Hm | apply NSetProps.Add_add].
      apply Nat.succ_inj in H. apply Nat.eqb_eq in H.
      constructor.
      * intro Hin'. apply set_of_iff in Hin'. exact (Hm Hin').
      * exact (IH H).
Qed.

(* ================================================================== *)
(* 版本冲突核验                                                        *)
(* ================================================================== *)

Definition pin_eqb (p1 p2 : pin) : bool :=
  Nat.eqb (requester p1) (requester p2) &&
  Nat.eqb (target p1) (target p2) &&
  Nat.eqb (lo (rng p1)) (lo (rng p2)) &&
  Nat.eqb (hi (rng p1)) (hi (rng p2)).

Lemma pin_eqb_eq : forall p q, pin_eqb p q = true <-> p = q.
Proof.
  destruct p as [r1 t1 [l1 h1]], q as [r2 t2 [l2 h2]].
  unfold pin_eqb; simpl.
  split.
  - intros H.
    apply andb_true_iff in H. destruct H as [H1 H4].
    apply andb_true_iff in H1. destruct H1 as [H2 H3].
    apply andb_true_iff in H2. destruct H2 as [Hr Ht].
    apply Nat.eqb_eq in Hr. apply Nat.eqb_eq in Ht.
    apply Nat.eqb_eq in H3. apply Nat.eqb_eq in H4.
    subst. reflexivity.
  - intros H; inversion H; subst.
    apply andb_true_iff. split.
    + apply andb_true_iff. split.
      * apply andb_true_iff. split; apply Nat.eqb_eq; reflexivity.
      * apply Nat.eqb_eq; reflexivity.
    + apply Nat.eqb_eq; reflexivity.
Qed.

(** 独立核验：两条约束确实在合并清单中、同名且区间不相交。 *)
Definition verify_conflict (m : manifest) (c : conflict_cert) : bool :=
  let p1 := cf_p1 c in let p2 := cf_p2 c in
  Nat.eqb (target p1) (target p2) &&
  pin_ok p1 && pin_ok p2 &&
  negb (overlap (rng p1) (rng p2)) &&
  existsb (pin_eqb p1) (pins m) &&
  existsb (pin_eqb p2) (pins m).

(** 冲突的命题含义：不存在任何整数版本能同时满足两条约束。 *)
Definition conflict_blocks (m : manifest) (c : conflict_cert) : Prop :=
  let p1 := cf_p1 c in let p2 := cf_p2 c in
  In p1 (pins m) /\ In p2 (pins m) /\
  target p1 = target p2 /\
  forall v : nat,
    lo (rng p1) <= v <= hi (rng p1) ->
    ~ (lo (rng p2) <= v <= hi (rng p2)).

Lemma verify_conflict_sound : forall m c,
  verify_conflict m c = true -> conflict_blocks m c.
Proof.
  intros m c H.
  unfold verify_conflict in H.
  apply andb_true_iff in H. destruct H as [H1 Hex2].
  apply andb_true_iff in H1. destruct H1 as [H2 Hex1].
  apply andb_true_iff in H2. destruct H2 as [H3 Hdisj].
  apply andb_true_iff in H3. destruct H3 as [H4 Hok2].
  apply andb_true_iff in H4. destruct H4 as [Ht Hok1].
  apply Nat.eqb_eq in Ht.
  apply existsb_exists in Hex1.
  apply existsb_exists in Hex2.
  destruct Hex1 as (p1' & Hp1 & Heq1). apply pin_eqb_eq in Heq1. subst p1'.
  destruct Hex2 as (p2' & Hp2 & Heq2). apply pin_eqb_eq in Heq2. subst p2'.
  unfold conflict_blocks.
  repeat split; try assumption.
  apply negb_true_iff in Hdisj.
  apply overlap_disjoint; assumption.
Qed.

(* ================================================================== *)
(* 生产者侧：合并钉版约束并检出互斥版本（同样会被抽取，可被独立核验）   *)
(* ================================================================== *)

Fixpoint first_overlap (i : interval) (ps : list pin) : option pin :=
  match ps with
  | [] => None
  | q :: qs => if overlap i (rng q) then Some q else first_overlap i qs
  end.

(** 生产者检出：同一 target 的桶中，第一条与新区间互斥（不相交）的约束。
    与核验器 verify_conflict 的 negb overlap 条件一致。 *)
Fixpoint first_disjoint (i : interval) (ps : list pin) : option pin :=
  match ps with
  | [] => None
  | q :: qs =>
      match overlap i (rng q) with
      | true => first_disjoint i qs
      | false => Some q
      end
  end.

Lemma first_disjoint_spec : forall i qs q,
  first_disjoint i qs = Some q ->
  In q qs /\ overlap i (rng q) = false.
Proof.
  induction qs as [| x xs IH]; intro q.
  - discriminate.
  - intro H.
    cbn in H.
    destruct (overlap i (rng x)) eqn:Hov.
    + destruct (IH q H) as [Hin Hf].
      split; [right; exact Hin | exact Hf].
    + injection H as Hx. subst.
      split; [left; reflexivity | exact Hov].
Qed.

Lemma existsb_pin_iff : forall ps q,
  existsb (pin_eqb q) ps = true <-> In q ps.
Proof.
  intros ps q.
  rewrite existsb_exists.
  split.
  - intros (r & Hin & Heq). apply pin_eqb_eq in Heq. subst. exact Hin.
  - intro Hin. exists q. split; [exact Hin |].
    apply pin_eqb_eq. reflexivity.
Qed.

Definition add_pin (st : NMap.t (list pin)) (p : pin)
  : NMap.t (list pin) + conflict_cert :=
  match NMap.find (target p) st with
  | None => inl (NMap.add (target p) [p] st)
  | Some known =>
      match first_disjoint (rng p) known with
      | Some q =>
          inr {| cf_p1 := q; cf_p2 := p; cf_origin1 := 0; cf_origin2 := 0 |}
      | None => inl (NMap.add (target p) (p :: known) st)
      end
  end.

Fixpoint check_pins (st : NMap.t (list pin)) (ps : list pin)
  : NMap.t (list pin) + conflict_cert :=
  match ps with
  | [] => inl st
  | p :: rest =>
      match add_pin st p with
      | inl st' => check_pins st' rest
      | inr c => inr c
      end
  end.

(** 状态不变量：每个桶中的约束都来自同一完整清单、同名且良构。 *)
Definition all_pins_ok (ps : list pin) : Prop :=
  Forall (fun q => pin_ok q = true) ps.

Definition bucket_ok (full : list pin) (t : name) (qs : list pin) : Prop :=
  Forall (fun q => target q = t /\ pin_ok q = true /\ In q full) qs.

Definition map_ok (st : NMap.t (list pin)) (full : list pin) : Prop :=
  forall t qs, NMap.find t st = Some qs -> bucket_ok full t qs.

Lemma add_pin_conflict_sound : forall full st p c,
  all_pins_ok full ->
  In p full ->
  map_ok st full ->
  add_pin st p = inr c ->
  verify_conflict {| pins := full; edges := [] |} c = true.
Proof.
  intros full st p c Hokp Hinp Hmok Hadd.
  unfold add_pin in Hadd.
  destruct (NMap.find (target p) st) as [known |] eqn:Hfind;
    [| discriminate Hadd].
  destruct (first_disjoint (rng p) known) as [q |] eqn:Hfd;
    [| discriminate Hadd].
  injection Hadd as Hc. subst c.
  apply first_disjoint_spec in Hfd as [Hin_known Hdisj].
  specialize (Hmok (target p) known Hfind) as Hb.
  unfold bucket_ok in Hb.
  rewrite Forall_forall in Hb.
  specialize (Hb q Hin_known) as [Ht [Hokq Hinfull]].
  unfold all_pins_ok in Hokp. rewrite Forall_forall in Hokp.
  assert (Hokp2 : pin_ok p = true) by exact (Hokp p Hinp).
  unfold verify_conflict. cbn.
  repeat (apply andb_true_iff; split).
  - apply Nat.eqb_eq. exact Ht.
  - exact Hokq.
  - exact Hokp2.
  - apply negb_true_iff.
    rewrite overlap_comm. exact Hdisj.
  - apply existsb_pin_iff. exact Hinfull.
  - apply existsb_pin_iff. exact Hinp.
Qed.

Lemma add_pin_preserves_ok : forall full st p st',
  all_pins_ok full ->
  In p full ->
  map_ok st full ->
  add_pin st p = inl st' ->
  map_ok st' full.
Proof.
  intros full st p st' Hokp Hinp Hmok Hadd t qs Hfind.
  unfold add_pin in Hadd.
  destruct (NMap.find (target p) st) as [known |] eqn:Hfd.
  - destruct (first_disjoint (rng p) known) as [q |] eqn:Hfj;
      [discriminate Hadd |].
    injection Hadd as Hst'. subst st'.
    destruct (Nat.eq_dec (target p) t) as [He | Hne].
    + subst t.
      rewrite NMapFacts.add_eq_o in Hfind by reflexivity.
      injection Hfind as Hq. subst qs.
      unfold bucket_ok.
      rewrite Forall_forall. intros x [Hx | Hx].
      { subst x.
        unfold all_pins_ok in Hokp. rewrite Forall_forall in Hokp.
        assert (Hok : pin_ok p = true) by exact (Hokp p Hinp).
        split. reflexivity.
        split. exact Hok.
        exact Hinp. }
      specialize (Hmok (target p) known Hfd) as Hb.
      unfold bucket_ok in Hb. rewrite Forall_forall in Hb.
      exact (Hb x Hx).
    + rewrite NMapFacts.add_neq_o in Hfind
        by (intro Hc; apply Hne; exact Hc).
      exact (Hmok t qs Hfind).
  - injection Hadd as Hst'. subst st'.
    destruct (Nat.eq_dec (target p) t) as [He | Hne].
    + subst t.
      rewrite NMapFacts.add_eq_o in Hfind by reflexivity.
      injection Hfind as Hq. subst qs.
      unfold bucket_ok.
      rewrite Forall_forall. intros x Hx.
      inversion Hx as [H | H]; [| contradiction H].
      subst x. unfold all_pins_ok in Hokp. rewrite Forall_forall in Hokp.
      assert (Hok : pin_ok p = true) by exact (Hokp p Hinp).
      split. reflexivity.
      split. exact Hok.
      exact Hinp.
    + rewrite NMapFacts.add_neq_o in Hfind
        by (intro Hc; apply Hne; exact Hc).
      exact (Hmok t qs Hfind).
Qed.

Lemma check_pins_conflict_sound : forall full c,
  all_pins_ok full ->
  check_pins (NMap.empty (list pin)) full = inr c ->
  verify_conflict {| pins := full; edges := [] |} c = true.
Proof.
  assert (Hgen : forall full st ps c,
    all_pins_ok full ->
    (forall q, In q ps -> In q full) ->
    map_ok st full ->
    check_pins st ps = inr c ->
    verify_conflict {| pins := full; edges := [] |} c = true).
  { intros full st0 ps c Hok Hinc Hmok.
    induction ps as [| p rest IH] in st0, Hmok, Hinc |- *.
    - intro H. discriminate H.
    - intro Hcheck.
      simpl in Hcheck.
      destruct (add_pin st0 p) as [st' | cf] eqn:Hadd.
      + apply (IH st'
          (fun q Hq => Hinc q (or_intror Hq))
          (add_pin_preserves_ok full st0 p st' Hok
             (Hinc p (or_introl eq_refl)) Hmok Hadd)
          Hcheck).
      + injection Hcheck as Hcc. subst c.
        exact (add_pin_conflict_sound full st0 p cf
                 Hok (Hinc p (or_introl eq_refl)) Hmok Hadd).
  }
  intros full c Hok Hcheck.
  apply (Hgen full (NMap.empty (list pin)) full c Hok).
  - intros q Hq. exact Hq.
  - intros t qs Hfind.
    rewrite NMapFacts.empty_o in Hfind. discriminate Hfind.
  - exact Hcheck.
Qed.

(* ================================================================== *)
(* 环核验                                                              *)
(* ================================================================== *)

Definition edge_set (es : list (name * name)) : ESet.t :=
  fold_left (fun s e => ESet.add e s) es ESet.empty.

Lemma edge_set_mem : forall es e,
  ESet.mem e (edge_set es) = true <-> In e es.
Proof.
  intros es e. unfold edge_set.
  assert (Hgen : forall xs (s : ESet.t),
    ESet.mem e
      (fold_left (fun acc x => ESet.add x acc) xs s) = true <->
    ESet.mem e s = true \/ In e xs).
  { induction xs as [| x0 xs IH]; intros s; simpl.
    - split.
      + left. trivial.
      + intros [H | Hin].
        * exact H.
        * contradiction.
    - rewrite IH.
      split.
      + intros [Hmem | Hin].
        * apply ESetFacts.mem_iff in Hmem.
          destruct (PairOT.eq_dec e x0) as [He | Hne].
          { right. left. exact (eq_sym He). }
          { left. apply ESetFacts.mem_iff.
            exact (@ESet.add_3 s x0 e
                     (fun Hc => Hne (eq_sym Hc)) Hmem). }
        * right. right. exact Hin.
      + intros [Hmem | [He | Hin]].
        * left. apply ESetFacts.mem_iff.
          apply ESetFacts.mem_iff in Hmem.
          exact (@ESet.add_2 s x0 e Hmem).
        * left. apply ESetFacts.mem_iff.
          exact (@ESet.add_1 s x0 e He).
        * right. exact Hin. }
  rewrite Hgen. split.
  - intros [Hempty | Hin].
    + apply ESetFacts.mem_iff in Hempty.
      exfalso. exact (ESet.empty_1 Hempty).
    + exact Hin.
  - intros H. right. exact H.
Qed.

(** 环边核验：cur 沿 rest 走，最后一条边回到 start；所有结点互不相同。 *)
Fixpoint vce (es : ESet.t) (seen : NSet.t)
            (cur : name) (rest : list name) (start : name) : bool :=
  match rest with
  | [] => false
  | [y] =>
      negb (NSet.mem y seen) &&
      ESet.mem (cur, y) es &&
      ESet.mem (y, start) es
  | y :: ys =>
      negb (NSet.mem y seen) &&
      ESet.mem (cur, y) es &&
      vce es (NSet.add y seen) y ys start
  end.

Definition verify_cycle (m : manifest) (c : cycle_cert) : bool :=
  vce (edge_set (edges m)) (NSet.singleton (cyc_start c))
      (cyc_start c) (cyc_rest c) (cyc_start c).

(** 环见证的命题形式。
    PathTo el from target path：从 from 沿 path（含 target、不含 from 的
    结点序列）走到 target，每一步都是 el 中的依赖边。 *)
Inductive PathTo (el : list (name * name)) :
    name -> name -> list name -> Prop :=
| PT_done : forall from, PathTo el from from []
| PT_step : forall from target next rest,
    In (from, next) el ->
    PathTo el next target rest ->
    PathTo el from target (next :: rest).

(** 环证书含义：从 start 出发，先沿 rest 中结点行走，最后一条边回到 start。
    即存在一条从 start 到 start 的非空有向闭链，其边全部在 el 中。
    与核验器 vce 的 (start, rest) 证书同形，可独立检查。 *)
Definition CycleWitness (el : list (name * name))
                        (start : name) (rest : list name) : Prop :=
  match rest with
  | [] => False
  | _ => PathTo el start start (rest ++ [start])
  end.

(** 核心归纳：vce 通过则存在从 cur 走回 start 的边路径，
    其结点序列为 rest ++ [start]（rest 非空）。 *)
Lemma vce_path : forall (el : list (name * name)) es start,
  (forall e, ESet.mem e es = true <-> In e el) ->
  forall seen cur rest,
  vce es seen cur rest start = true ->
  PathTo el cur start (rest ++ [start]).
Proof.
  intros el es start Hmem seen cur rest.
  revert seen cur.
  induction rest as [| y rest' IH].
  - intros s0 c0 H. exact (False_ind _ (Bool.diff_false_true H)).
  - intros seen cur H.
    destruct rest' as [| z ys].
    + (* rest = [y]：cur->y，再 y->start *)
      simpl in H.
      apply andb_true_iff in H. destruct H as [H1 He2].
      apply andb_true_iff in H1. destruct H1 as [_ He1].
      apply Hmem in He1. apply Hmem in He2.
      apply PT_step with (next := y) (rest := [start]).
      * exact He1.
      * apply PT_step with (next := start) (rest := []).
        exact He2. exact (PT_done el start).
    + (* rest = y :: z :: ys：走 cur->y，再递归；app 结合律自动成立 *)
      simpl in H.
      apply andb_true_iff in H. destruct H as [H1 Hrec].
      apply andb_true_iff in H1. destruct H1 as [_ He1].
      apply Hmem in He1.
      apply PT_step with (next := y) (rest := (z :: ys) ++ [start]).
      * exact He1.
      * exact (IH (NSet.add y seen) y Hrec).
Qed.

Lemma vce_sound : forall (el : list (name * name)) es seen cur rest start,
  cur = start ->
  vce es seen cur rest start = true ->
  (forall e, ESet.mem e es = true <-> In e el) ->
  CycleWitness el start rest.
Proof.
  intros el es seen cur rest start Hcs H Hmem.
  subst cur.
  unfold CycleWitness.
  destruct rest as [| y ys].
  - exact (False_ind _ (Bool.diff_false_true H)).
  - exact (vce_path el es start Hmem seen start (y :: ys) H).
Qed.

Lemma verify_cycle_sound : forall m c,
  verify_cycle m c = true ->
  CycleWitness (edges m) (cyc_start c) (cyc_rest c).
Proof.
  intros m c H.
  apply vce_sound with
    (es := edge_set (edges m))
    (seen := NSet.singleton (cyc_start c))
    (cur := cyc_start c)
    (start := cyc_start c).
  - reflexivity.
  - exact H.
  - exact (edge_set_mem (edges m)).
Qed.

(** 环的后果：任何满足全部依赖边的安装顺序都不存在。
    沿闭链反复应用“后继位置严格小于前驱”，得到 index0 start o < 自身。 *)
Lemma cw_no_topo : forall el start rest o,
  CycleWitness el start rest ->
  (forall u v, In (u, v) el ->
     In u o /\ In v o /\ index0 v o < index0 u o) ->
  False.
Proof.
  assert (Hpt_le : forall el from cur path o,
    PathTo el from cur path ->
    (forall u v, In (u, v) el ->
       In u o /\ In v o /\ index0 v o < index0 u o) ->
    index0 cur o <= index0 from o).
  { intros el from cur path o Hpath.
    generalize dependent o.
    induction Hpath as [s | s target nxt r2 Hedge Hsub IH].
    - intros o Htopo. apply Nat.le_refl.
    - intros o Htp.
      assert (Hlt : index0 nxt o < index0 s o)
        by (destruct (Htp s nxt Hedge) as [_ [_ H]]; exact H).
      apply Nat.le_trans with (m := index0 nxt o).
      + apply IH. exact Htp.
      + apply Nat.lt_le_incl. exact Hlt. }
  assert (Hpt_lt : forall el from cur nxt path o,
    PathTo el from cur (nxt :: path) ->
    (forall u v, In (u, v) el ->
       In u o /\ In v o /\ index0 v o < index0 u o) ->
    index0 cur o < index0 from o).
  { intros el from cur nxt path o Hpath Htp.
    inversion Hpath as [| a b c d H1 H2].
    subst.
    assert (Hlt : index0 nxt o < index0 from o)
      by (destruct (Htp from nxt H1) as [_ [_ Hx]]; exact Hx).
    apply Nat.le_lt_trans with (m := index0 nxt o).
    + exact (Hpt_le el nxt cur path o H2 Htp).
    + exact Hlt. }
  intros el start rest o Hcw Htopo.
  unfold CycleWitness in Hcw.
  destruct rest as [| y ys].
  - exact Hcw.
  - exact (Nat.lt_irrefl (index0 start o)
             (Hpt_lt el start start y (ys ++ [start]) o Hcw Htopo)).
Qed.

(* ================================================================== *)
(* 安装顺序（成功证书）核验                                            *)
(* ================================================================== *)

Fixpoint build_pos (o : list name) (acc : nat) : NMap.t nat :=
  match o with
  | [] => NMap.empty nat
  | x :: xs => NMap.add x acc (build_pos xs (S acc))
  end.

Fixpoint build_ver (vs : list (name * version)) : NMap.t version :=
  match vs with
  | [] => NMap.empty version
  | (n, v) :: rest => NMap.add n v (build_ver rest)
  end.

Lemma build_pos_correct : forall o acc n,
  NMap.find n (build_pos o acc) =
    if existsb (fun x => Nat.eqb x n) o
    then Some (index n o acc)
    else None.
Proof.
  induction o as [| x xs IH]; intros acc n; simpl.
  - rewrite NMapFacts.empty_o. reflexivity.
  - destruct (Nat.eq_dec x n) as [He | Hne].
    + subst.
      rewrite NMapFacts.add_eq_o by reflexivity.
      rewrite Nat.eqb_refl. reflexivity.
    + rewrite NMapFacts.add_neq_o by (intro Hc; apply Hne; exact Hc).
      rewrite IH.
      rewrite (proj2 (Nat.eqb_neq x n) Hne).
      reflexivity.
Qed.

(** existsb 与 In 的等价（布尔判定与命题成员关系）。 *)
Lemma existsb_In_iff : forall o n,
  existsb (fun x => Nat.eqb x n) o = true <-> In n o.
Proof.
  induction o as [| x xs IH]; intro n; simpl.
  - split; [discriminate | tauto].
  - split.
    + destruct (Nat.eq_dec x n) as [He | Hne].
      * subst. rewrite Nat.eqb_refl. intro H. left. reflexivity.
      * rewrite (proj2 (Nat.eqb_neq x n) Hne), orb_false_l.
        intro H. right. exact (proj1 (IH n) H).
    + destruct (Nat.eq_dec x n) as [He | Hne].
      * subst. intro H. rewrite Nat.eqb_refl. reflexivity.
      * intro Hd.
        elim Hd.
        { exact (fun Hc => False_ind _ (Hne Hc)). }
        { intro H.
          rewrite (proj2 (Nat.eqb_neq x n) Hne), orb_false_l.
          exact (proj2 (IH n) H). }
Qed.

(** 无重复列表中，build_pos 能找到名字 iff 名字在列表中，
    且找到的位置正是 index0。 *)
Lemma build_pos_find_nodup : forall o n,
  NoDup o ->
  (NMap.find n (build_pos o 0) = Some (index0 n o) <-> In n o).
Proof.
  intros o n Hnd.
  rewrite build_pos_correct.
  split.
  - intros H. destruct (existsb (fun x => Nat.eqb x n) o) eqn:He.
    + apply existsb_In_iff. exact He.
    + discriminate H.
  - intro Hin. rewrite (proj2 (existsb_In_iff o n) Hin). reflexivity.
Qed.

(** 版本赋值无同名重复时，build_ver 的 MapsTo 与列表成员关系直接等价。 *)
Lemma build_ver_nodup_mapsto : forall vs,
  NoDup (map fst vs) ->
  forall n v,
    NMap.MapsTo n v (build_ver vs) <-> In (n, v) vs.
Proof.
  induction vs as [| (x, w) xs IH]; intros Hnd n v; simpl.
  - split.
    + intro H. apply NMapFacts.empty_mapsto_iff in H. contradiction.
    + tauto.
  - inversion Hnd as [| ? ? Hnin Hrest]; subst.
    rewrite NMapFacts.add_mapsto_iff.
    destruct (Nat.eq_dec x n) as [He | Hne].
    + subst. split.
      * intros [[_ Hv] | [Hc _]].
        { subst. left. reflexivity. }
        { exfalso. exact (Hc (eq_refl n)). }
      * intros [H | Hin].
        { inversion H; subst. left; split; reflexivity. }
        { exfalso. apply Hnin. apply in_map with (f := fst) in Hin. exact Hin. }
    + split.
      * intros [[Hc _] | [_ Hm]].
        { exfalso. exact (Hne Hc). }
        right. apply (IH Hrest n v). exact Hm.
      * intros [H | Hin].
        { inversion H; subst. exfalso. exact (Hne (eq_refl n)). }
        { right. split; [intro Hc; apply Hne; exact Hc |].
          apply (IH Hrest n v). exact Hin. }
Qed.

Fixpoint check_edges (pos : NMap.t nat) (es : list (name * name)) : bool :=
  match es with
  | [] => true
  | (u, v) :: rest =>
      match NMap.find u pos, NMap.find v pos with
      | Some pu, Some pv => (pv <? pu) && check_edges pos rest
      | _, _ => false
      end
  end.

Fixpoint check_pins_plan (ver : NMap.t version) (ps : list pin) : bool :=
  match ps with
  | [] => true
  | p :: rest =>
      match NMap.find (target p) ver with
      | Some v =>
          (lo (rng p) <=? v) && (v <=? hi (rng p)) &&
          check_pins_plan ver rest
      | None => false
      end
  end.

Fixpoint check_coverage (pos : NMap.t nat)
                        (vs : list (name * version)) : bool :=
  match vs with
  | [] => true
  | (n, _) :: rest =>
      NMap.mem n pos && check_coverage pos rest
  end.

Fixpoint check_order_versions (ver : NMap.t version) (o : list name) : bool :=
  match o with
  | [] => true
  | n :: rest =>
      match NMap.find n ver with
      | Some _ => check_order_versions ver rest
      | None => false
      end
  end.

Definition verify_plan (m : manifest) (p : plan) : bool :=
  let pos := build_pos (order p) 0 in
  let ver := build_ver (ver_assign p) in
  distinctb (order p) &&
  distinctb (map fst (ver_assign p)) &&
  check_edges pos (edges m) &&
  check_pins_plan ver (pins m) &&
  check_coverage pos (ver_assign p) &&
  check_order_versions ver (order p).

(** 成功证书的命题含义。 *)
Definition PlanValid (m : manifest) (p : plan) : Prop :=
  NoDup (order p) /\
  NoDup (map fst (ver_assign p)) /\
  (forall u v, In (u, v) (edges m) ->
     In u (order p) /\ In v (order p) /\
     index0 v (order p) < index0 u (order p)) /\
  (forall q, In q (pins m) ->
     exists v : version,
       In (target q, v) (ver_assign p) /\
       lo (rng q) <= v <= hi (rng q)) /\
  (forall n, In n (order p) <->
     exists v, In (n, v) (ver_assign p)).

(** find 返回 Some 即说明名字在列表中（不需要 NoDup）。 *)
Lemma build_pos_some_in : forall o acc n k,
  NMap.find n (build_pos o acc) = Some k -> In n o.
Proof.
  intros o acc n k H.
  rewrite build_pos_correct in H.
  destruct (existsb (fun x => Nat.eqb x n) o) eqn:He.
  - apply existsb_In_iff. exact He.
  - discriminate H.
Qed.

(** find 返回 Some k 时，k 就是 index（acc=0 时即 index0）。 *)
Lemma build_pos_some_index : forall o n k,
  NMap.find n (build_pos o 0) = Some k -> k = index0 n o.
Proof.
  intros o n k H.
  rewrite build_pos_correct in H.
  destruct (existsb (fun x => Nat.eqb x n) o) eqn:He.
  - injection H as Hk. symmetry. exact Hk.
  - discriminate H.
Qed.

Lemma check_edges_sound : forall pos es o,
  pos = build_pos o 0 ->
  check_edges pos es = true ->
  forall u v, In (u, v) es ->
    In u o /\ In v o /\ index0 v o < index0 u o.
Proof.
  intros pos es o Hpos Hc.
  induction es as [| (a, b) es' IH]; intros u v Hin.
  - contradiction Hin.
  - destruct Hin as [He | Hin'].
    + injection He as -> ->.
      simpl in Hc. rewrite Hpos in Hc.
      destruct (NMap.find u (build_pos o 0)) as [pu |] eqn:Hu;
        [| discriminate Hc].
      destruct (NMap.find v (build_pos o 0)) as [pv |] eqn:Hv;
        [| discriminate Hc].
      apply andb_true_iff in Hc as [Hlt _].
      apply Nat.ltb_lt in Hlt.
      assert (Hiu : In u o) by exact (build_pos_some_in o 0 u pu Hu).
      assert (Hiv : In v o) by exact (build_pos_some_in o 0 v pv Hv).
      assert (Epu : pu = index0 u o) by exact (build_pos_some_index o u pu Hu).
      assert (Epv : pv = index0 v o) by exact (build_pos_some_index o v pv Hv).
      rewrite Epu, Epv in Hlt.
      exact (conj Hiu (conj Hiv Hlt)).
    + simpl in Hc.
      destruct (NMap.find a pos) as [pa |] eqn:Ha;
        [| discriminate Hc].
      destruct (NMap.find b pos) as [pb |] eqn:Hb;
        [| discriminate Hc].
      apply andb_true_iff in Hc as [_ Hrest].
      exact (IH Hrest u v Hin').
Qed.

Lemma check_pins_plan_sound : forall ver ps,
  check_pins_plan ver ps = true ->
  forall q, In q ps ->
    exists v, NMap.MapsTo (target q) v ver /\
              lo (rng q) <= v <= hi (rng q).
Proof.
  induction ps as [| p rest IH]; intro Hcheck; intros q Hin.
  - contradiction Hin.
  - destruct Hin as [He | Hin'].
    + subst q. simpl in Hcheck.
      destruct (NMap.find (target p) ver) as [v |] eqn:Hf;
        [| discriminate Hcheck].
      apply andb_true_iff in Hcheck as [H1 Hrest].
      apply andb_true_iff in H1 as [Hlo Hhi].
      apply Nat.leb_le in Hlo. apply Nat.leb_le in Hhi.
      exists v. split.
      * apply NMapFacts.find_mapsto_iff. exact Hf.
      * split; assumption.
    + simpl in Hcheck.
      destruct (NMap.find (target p) ver) as [v |] eqn:Hf;
        [| discriminate Hcheck].
      apply andb_true_iff in Hcheck as [_ Hrest].
      exact (IH Hrest q Hin').
Qed.

Lemma check_coverage_sound : forall pos vs o,
  pos = build_pos o 0 ->
  check_coverage pos vs = true ->
  forall n v, In (n, v) vs -> In n o.
Proof.
  intros pos vs o Hpos Hcov.
  induction vs as [| (x, w) rest IH]; intros n v Hin.
  - contradiction Hin.
  - destruct Hin as [He | Hin'].
    + injection He as Hn Hv. subst x w.
      simpl in Hcov.
      apply andb_true_iff in Hcov as [Hmem _].
      apply NMapFacts.mem_in_iff in Hmem.
      apply NMapFacts.in_find_iff in Hmem.
      destruct (NMap.find n pos) as [k |] eqn:Hf.
      * rewrite Hpos in Hf.
        exact (build_pos_some_in o 0 n k Hf).
      * exact (False_ind _ (Hmem eq_refl)).
    + simpl in Hcov.
      apply andb_true_iff in Hcov as [_ Hrest].
      exact (IH Hrest n v Hin').
Qed.

Lemma check_order_versions_sound : forall ver o,
  check_order_versions ver o = true ->
  forall n, In n o -> exists v, NMap.MapsTo n v ver.
Proof.
  intros ver o Hcheck.
  induction o as [| x rest IH]; intros n Hin.
  - contradiction Hin.
  - destruct Hin as [He | Hin'].
    + subst x. simpl in Hcheck.
      destruct (NMap.find n ver) as [v |] eqn:Hf.
      * exists v. apply NMapFacts.find_mapsto_iff. exact Hf.
      * discriminate Hcheck.
    + simpl in Hcheck.
      destruct (NMap.find x ver) as [v |] eqn:Hf.
      * exact (IH Hcheck n Hin').
      * discriminate Hcheck.
Qed.

Lemma verify_plan_sound : forall m p,
  verify_plan m p = true -> PlanValid m p.
Proof.
  intros m p H.
  unfold verify_plan in H.
  set (pos := build_pos (order p) 0) in H.
  set (ver := build_ver (ver_assign p)) in H.
  repeat (apply andb_true_iff in H; destruct H as [H ?]).
  assert (Hnd_o : NoDup (order p))
    by exact (distinctb_sound (order p) H).
  assert (Hnd_v : NoDup (map fst (ver_assign p)))
    by exact (distinctb_sound (map fst (ver_assign p)) H4).
  unfold PlanValid.
  split. exact Hnd_o.
  split. exact Hnd_v.
  split.
  { intros uu vv Hin_e.
    exact (check_edges_sound pos (edges m) (order p) (eq_refl _) H3 uu vv Hin_e). }
  split.
  { intros q Hin.
    destruct (check_pins_plan_sound ver (pins m) H2 q Hin) as (v & Hmt & Hrange).
    exists v. split.
    - exact (proj1 (build_ver_nodup_mapsto (ver_assign p) Hnd_v (target q) v) Hmt).
    - exact Hrange. }
  intro n. split.
  - intro Hin.
    destruct (check_order_versions_sound ver (order p) H0 n Hin) as (v & Hmt).
    exists v.
    exact (proj1 (build_ver_nodup_mapsto (ver_assign p) Hnd_v n v) Hmt).
  - intros (v & Hin).
    exact (check_coverage_sound pos (ver_assign p) (order p)
             (eq_refl _) H1 n v Hin).
Qed.

(* ================================================================== *)
(* 总核验入口：对任一结论独立复核                                       *)
(* ================================================================== *)

Definition verify_verdict (m : manifest) (v : verdict) : bool :=
  match v with
  | VOk p => verify_plan m p
  | VConflict c => verify_conflict m c
  | VCycle c => verify_cycle m c
  end.

(* ================================================================== *)
(* 抽取到 OCaml：nat 映射为机器整数，供十万边规模运行                  *)
(* ================================================================== *)

Extraction Language OCaml.
(* 核心归纳类型映射为 OCaml 原生类型，使手写运行时与抽取代码共享同一套
   bool / list / 元组表示。 *)
Extract Inductive bool => "bool" [ "true" "false" ].
Extract Inductive list => "list" [ "[]" "(::)" ].
Extract Inductive prod => "( * )" [ "(,)" ].
Extract Inductive sumbool => "bool" [ "true" "false" ].
Extract Inductive nat => int [ "0" "Stdlib.succ" ]
  "(fun fO fS n -> if n=0 then fO () else fS (n-1))".
Extract Constant plus => "Extract_support.coq_plus".
Extract Constant mult => "Extract_support.coq_mult".
Extract Constant Nat.compare => "Extract_support.coq_compare".
Extract Constant Nat.eqb => "Extract_support.coq_eqb".
Extract Constant Nat.leb => "Extract_support.coq_leb".
Extract Constant Nat.ltb => "Extract_support.coq_ltb".
Extract Constant max => "Extract_support.coq_max".
Extract Constant min => "Extract_support.coq_min".

Cd "build/extract".
Separate Extraction
  verify_verdict verify_plan verify_conflict verify_cycle
  check_pins first_overlap first_disjoint distinctb index0.
Cd "../..".
