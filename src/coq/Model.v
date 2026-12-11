(* -*- coding: utf-8 -*-
   Model.v — 离线套件合并核验的基础模型（第一部分）

   本文件只包含可独立理解的领域定义：
     * 整数版本（用 Coq nat 表示，抽取到 OCaml int）
     * 版本区间 [lo, hi]
     * 同名钉版约束 Pin（某套件要求另一个同名套件 B 的版本落在区间内）
     * 清单 Manifest（钉版列表 + 依赖有向边列表）
   不依赖任何外部包仓库；所有数据都是合成的。 *)

Require Import Coq.Strings.String.
Require Import Coq.Lists.List.
Require Import Coq.Arith.PeanoNat.
Require Import Coq.Arith.Compare_dec.
Require Import Coq.Bool.Bool.
Require Import Coq.Structures.Orders.
Require Import Coq.Structures.OrderedType.
Import ListNotations.
Open Scope nat_scope.

Definition name := nat.
Definition version := nat.

(** 整数版本区间，两端都闭包：lo <= v <= hi。 *)
Record interval : Set :=
  { lo : nat; hi : nat }.

(** 一条钉版约束：套件 [requester] 要求套件 [target] 的版本属于 [rng]。
    两个不同清单对同一 target 提出互斥区间时，合并即产生版本冲突。 *)
Record pin : Set :=
  { requester : name; target : name; rng : interval }.

(** 清单 = 钉版约束 + 依赖边（u 依赖 v，安装时 v 必须先于 u）。 *)
Record manifest : Set :=
  { pins : list pin; edges : list (name * name) }.

(** 良构区间：下界不超过上界。 *)
Definition interval_ok (i : interval) : bool :=
  (lo i <=? hi i).

Definition pin_ok (p : pin) : bool := interval_ok (rng p).

(** 两区间是否相交（存在公共整数版本）。 *)
Definition overlap (i1 i2 : interval) : bool :=
  (lo i1 <=? hi i2) && (lo i2 <=? hi i1).

Lemma overlap_comm : forall i1 i2, overlap i1 i2 = overlap i2 i1.
Proof.
  intros [l1 h1] [l2 h2].
  unfold overlap.
  apply Bool.andb_comm.
Qed.

Lemma overlap_true_iff : forall i1 i2,
  interval_ok i1 = true -> interval_ok i2 = true ->
  (overlap i1 i2 = true <->
   exists v : nat, lo i1 <= v <= hi i1 /\ lo i2 <= v <= hi i2).
Proof.
  intros i1 i2 H1 H2. unfold overlap in *.
  destruct i1 as [l1 h1], i2 as [l2 h2]; simpl in *.
  apply Nat.leb_le in H1; apply Nat.leb_le in H2.
  split.
  - intros Hov. apply andb_true_iff in Hov as [Hl Hr].
    apply Nat.leb_le in Hl; apply Nat.leb_le in Hr.
    exists (max l1 l2).
    destruct (Nat.le_ge_cases l1 l2) as [Hle | Hge].
    + rewrite Nat.max_r in * by exact Hle.
      split; split; auto with arith.
    + rewrite Nat.max_l in * by exact Hge.
      split; split; auto with arith.
  - intros Hex. destruct Hex as (v & [Hl1 Hr1] & [Hl2 Hr2]).
    apply andb_true_iff; split; apply Nat.leb_le.
    + exact (Nat.le_trans l1 v h2 Hl1 Hr2).
    + exact (Nat.le_trans l2 v h1 Hl2 Hr1).
Qed.

Lemma overlap_disjoint : forall i1 i2,
  interval_ok i1 = true -> interval_ok i2 = true ->
  overlap i1 i2 = false ->
  (forall v : nat,
    (lo i1 <= v <= hi i1) -> ~ (lo i2 <= v <= hi i2)).
Proof.
  intros i1 i2 H1 H2 Hd v Hv1 Hv2.
  destruct (overlap_true_iff i1 i2 H1 H2) as [_ Himp].
  assert (Hov : overlap i1 i2 = true).
  { apply Himp. exists v. split; assumption. }
  rewrite Hov in Hd. discriminate Hd.
Qed.

(** nat 上的 OrderedType，供 AVL 有限映射/集合使用。
    compare 直接使用 Nat.compare，抽取后映射到 OCaml Stdlib.compare。 *)
Module NatOT <: OrderedType.
  Definition t := nat.
  Definition eq := @eq nat.
  Definition lt := Nat.lt.

  Lemma eq_refl : forall x : t, eq x x. Proof. reflexivity. Qed.
  Lemma eq_sym : forall x y : t, eq x y -> eq y x.
  Proof. intros x y H; symmetry; exact H. Qed.
  Lemma eq_trans : forall x y z : t, eq x y -> eq y z -> eq x z.
  Proof. intros x y z H1 H2; etransitivity; eassumption. Qed.

  Lemma lt_trans : forall x y z : t, lt x y -> lt y z -> lt x z.
  Proof. exact Nat.lt_trans. Qed.
  Lemma lt_not_eq : forall x y : t, lt x y -> ~ eq x y.
  Proof.
    intros x y Hl He. apply Nat.lt_neq in Hl. exact (Hl He).
  Qed.

  Definition compare (x y : nat) : Compare lt eq x y.
  Proof.
    case_eq (Nat.compare x y); intro E.
    - apply EQ. apply Nat.compare_eq_iff; exact E.
    - apply LT. apply Nat.compare_lt_iff; exact E.
    - apply GT. apply Nat.compare_gt_iff; exact E.
  Defined.

  Definition eq_dec (x y : nat) : {eq x y} + {~ eq x y}.
  Proof. exact (Nat.eq_dec x y). Defined.

  Global Instance eq_equiv : Equivalence eq.
  Proof.
    constructor; [exact eq_refl | exact eq_sym | exact eq_trans].
  Qed.
  Global Instance lt_strorder : StrictOrder lt.
  Proof.
    constructor.
    - exact Nat.lt_irrefl.
    - exact Nat.lt_trans.
  Qed.
  Lemma lt_strorder' : StrictOrder lt. Proof. exact lt_strorder. Qed.
End NatOT.
