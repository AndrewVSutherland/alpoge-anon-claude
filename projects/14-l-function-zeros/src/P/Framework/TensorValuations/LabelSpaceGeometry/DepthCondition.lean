module

public import P.Framework.TensorValuations.LabelSpaceGeometry.ComapSubmoduleIdentity
public import P.Framework.TensorValuations.LabelSpaceGeometry.EvalLePow

@[expose] public section

open Finset Filter Topology

namespace ArithmeticProofFramework

namespace TensorValuation
variable {P : Type} (F : TensorValuation P)

def DepthCondition (O : Option MemConstMaxMaxData) (F : TensorValuation P) : Prop := ∀ O' ∈ O, F.distLeAdd O'

private theorem DepthCondition.comapSubmodule {Q : Type} {O : Option MemConstMaxMaxData} {F : TensorValuation P} (hF : F.DepthCondition O)
    (f : Q → P) : (F.comapSubmodule f).DepthCondition O :=
  fun O' h => distLeAdd.comapSubmodule (hF O' h) f

private theorem comapSubmoduleEqElim {Z Ω : Type} [Fintype Ω] {O : Option MemConstMaxMaxData} (hF : F.DepthCondition O)
    (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1) (σ : Ω → Z → P) :
    ∃ G : TensorValuation (P ⊕ Z), G.DepthCondition O ∧ G.comapSubmodule Sum.inl = F ∧
      ∀ a b, G.d a b ≤ ∑ ω, w ω * F.d (Sum.elim id (σ ω) a) (Sum.elim id (σ ω) b) := by
  obtain ⟨G, hG, errInProof_15, hle⟩ : ∃ G : TensorValuation (P ⊕ Z), G.DepthCondition O ∧ G.comapSubmodule Sum.inl = F ∧
      ∀ x, G.val x ≤ ∑ ω, w ω * (F.comapSubmodule (Sum.elim id (σ ω))).val x := by
    cases O with
    | none => exact (F.comapSubmoduleIdentity_31 w hw hw1 σ).imp fun _ h => ⟨by simp [DepthCondition], h⟩
    | some O => exact (F.comapSubmoduleIdentity_40 O (hF O rfl) w hw hw1 σ).imp fun _ h =>
        ⟨fun _ e => by cases e; exact h.1, h.2⟩
  refine ⟨G, hG, errInProof_15, fun a b =>
    (div_le_div_of_nonneg_right (hle _) (Real.log_nonneg one_le_two)).trans_eq ?_⟩
  rw [sum_div]
  exact sum_congr rfl fun ω _ => (mul_div_assoc _ _ _).trans (congrArg (w ω * ·) (F.comapSubmoduleIdentity_4 _ a b))

private noncomputable def measureInProof_8 (N : ℕ) (ω : Fin N) (z : P × P × ℝ) : P :=
  if ω.val < ⌈z.2.2 * N⌉₊ then z.2.1 else z.1

private theorem ncardCard {N : ℕ} (hN : 0 < N) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    ∃ s : ℝ, r ≤ s ∧ s ≤ r + 1 / N ∧ ∀ a b : ℝ,
      ∑ ω : Fin N, (1 / N : ℝ) * (if ω.val < ⌈r * N⌉₊ then a else b) = s * a + (1 - s) * b := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hk : ⌈r * N⌉₊ ≤ N := Nat.ceil_le.2 (by nlinarith [hr.2])
  refine ⟨⌈r * N⌉₊ / N, ?_, ?_, fun a b => ?_⟩
  · rw [le_div_iff₀ hN']; exact Nat.le_ceil _
  · rw [div_le_iff₀ hN', add_mul, one_div_mul_cancel hN'.ne']
    exact (Nat.ceil_lt_add_one (by nlinarith [hr.1])).le
  · rw [← mul_sum, sum_ite, sum_const, sum_const,
      Nat.eq_sub_of_add_eq' (card_filter_add_card_filter_not _), Fin.card_filter_val_lt,
      card_univ, Fintype.card_fin, min_eq_right hk, nsmul_eq_mul, nsmul_eq_mul, Nat.cast_sub hk]
    field_simp

private def algebraMapIdentity : P ⊕ P × P × ℝ → P := Sum.elim id Prod.fst

private noncomputable def finrankExp_2 : P ⊕ P × P × ℝ → ℝ := Sum.elim 0 fun z => F.d z.1 z.2.1

private theorem elimLeFinrankExp (N : ℕ) (ω : Fin N) (a : P ⊕ P × P × ℝ) :
    F.d (algebraMapIdentity a) (Sum.elim id (measureInProof_8 N ω) a) ≤ F.finrankExp_2 a := by
  rcases a with p | z <;> simp [algebraMapIdentity, finrankExp_2, measureInProof_8, F.valueEqZero_35]
  split_ifs <;> simp [F.valueEqZero_35, F.valueNonneg_14]

private theorem comapSubmoduleEqFinrankExp {O : Option MemConstMaxMaxData} (hF : F.DepthCondition O) {N : ℕ}
    (hN : 0 < N) :
    ∃ G : TensorValuation (P ⊕ P × P × ℝ), G.DepthCondition O ∧ G.comapSubmodule Sum.inl = F ∧
      (∀ a b, G.d a b ≤ F.finrankExp_2 a + F.d (algebraMapIdentity a) (algebraMapIdentity b) + F.finrankExp_2 b) ∧
      ∀ p q, ∀ r ∈ Set.Icc (0 : ℝ) 1,
        G.d (.inl p) (.inr (p, q, r)) ≤ (r + 1 / N) * F.d p q ∧
          G.d (.inr (p, q, r)) (.inl q) ≤ (1 - r) * F.d p q := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hsum : ∑ _ω : Fin N, (1 / N : ℝ) = 1 := by
    simp [hN'.ne']
  obtain ⟨G, hG, errInProof_15, differentiableAtInProof_33⟩ :=
    F.comapSubmoduleEqElim hF (fun _ : Fin N => (1 / N : ℝ)) (fun _ => by positivity) hsum (measureInProof_8 N)
  refine ⟨G, hG, errInProof_15, fun a b => (differentiableAtInProof_33 a b).trans ?_, fun p q r hr => ?_⟩
  · refine (sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left ?_ (by positivity)).trans_eq
      (by rw [← sum_mul, hsum, one_mul])
    have h1 := F.elimLeFinrankExp N ω a
    rw [F.orCommEq] at h1
    linarith [F.elimLeFinrankExp N ω b,
      F.addBound_12 (Sum.elim id (measureInProof_8 N ω) a) (algebraMapIdentity a) (Sum.elim id (measureInProof_8 N ω) b),
      F.addBound_12 (algebraMapIdentity a) (algebraMapIdentity b) (Sum.elim id (measureInProof_8 N ω) b)]
  obtain ⟨s, hrs, hsr, hs⟩ := ncardCard hN hr
  have hd := F.valueNonneg_14 p q
  refine ⟨(differentiableAtInProof_33 _ _).trans ?_, (differentiableAtInProof_33 _ _).trans ?_⟩ <;>
    simp only [Sum.elim_inl, Sum.elim_inr, id_eq, measureInProof_8, apply_ite (F.d p), apply_ite F.d,
      ite_apply, hs, F.valueEqZero_35, mul_zero, add_zero, zero_add]
  exacts [mul_le_mul_of_nonneg_right hsr hd, mul_le_mul_of_nonneg_right (by linarith) hd]

theorem comapSubmoduleEqIcc (O : Option MemConstMaxMaxData) (hF : F.DepthCondition O) :
    ∃ G : TensorValuation (P ⊕ P × P × ℝ), G.DepthCondition O ∧ G.comapSubmodule Sum.inl = F ∧
      ∀ p q, ∀ r ∈ Set.Icc (0 : ℝ) 1,
      G.d (.inl p) (.inr (p, q, r)) = r * F.d p q ∧
        G.d (.inr (p, q, r)) (.inl q) = (1 - r) * F.d p q := by
  choose G hG errInProof_15 hBaseMembership depthInProof_24 using
    fun n : ℕ => F.comapSubmoduleEqFinrankExp hF (by omega : 0 < n + 1)
  obtain ⟨L, hL, hLLeM⟩ :=
    existsTendstoFilter (hyperfilter ℕ) G fun a b => ⟨_, .of_forall fun n => hBaseMembership n a b⟩
  have hLF : L.comapSubmodule Sum.inl = F := TensorValuation.ext <| funext fun x =>
    tendsto_nhds_unique (hL _) (tendsto_const_nhds.congr fun n => by rw [← errInProof_15 n]; rfl)
  refine ⟨L, fun O' h => hLLeM O' (.of_forall fun n => hG n O' h), hLF, fun p q r hr => ?_⟩
  have hinImpl : L.d (.inl p) (.inl q) = F.d p q := by rw [← L.comapSubmoduleIdentity_4 Sum.inl p q, hLF]
  have t := (((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add r).mul_const
    (F.d p q)).mono_left Nat.hyperfilter_le_atTop
  rw [add_zero] at t
  have h1 := le_of_tendsto_of_tendsto' (tendstoGt_3 hL _ _) t fun n => by
    simpa using (depthInProof_24 n p q r hr).1
  have h2 := le_of_tendsto_of_tendsto' (tendstoGt_3 hL _ _) tendsto_const_nhds
    fun n => (depthInProof_24 n p q r hr).2
  have h3 := L.addBound_12 (.inl p) (.inr (p, q, r)) (.inl q)
  rw [hinImpl] at h3
  constructor <;> linarith

private inductive VarNatNegPairCases (P : Type) : Type
  | of (p : P)
  | aMemIntermediateField (a b : VarNatNegPairCases P) (r : ℝ)

private def VarNatNegPairCases.depth : VarNatNegPairCases P → ℕ
  | .of _ => 0
  | .aMemIntermediateField a b _ => max a.depth b.depth + 1

private def VarNatNegPairCases.matrixEqCard : VarNatNegPairCases P → P
  | .of p => p
  | .aMemIntermediateField a _ _ => a.matrixEqCard

private def VarNatNegPairCases.inlBound (n : ℕ) : VarNatNegPairCases P → VarNatNegPairCases P ⊕ VarNatNegPairCases P × VarNatNegPairCases P × ℝ
  | .of p => .inl (.of p)
  | .aMemIntermediateField a b r => if max a.depth b.depth + 1 ≤ n then .inl (.aMemIntermediateField a b r) else .inr (a, b, r)

private theorem VarNatNegPairCases.inlBoundEqInl {n : ℕ} {t : VarNatNegPairCases P} (h : t.depth ≤ n) :
    t.inlBound n = .inl t := by
  cases t with
  | of p => rfl
  | aMemIntermediateField a b r => simp only [VarNatNegPairCases.inlBound]; exact if_pos h

private def InsertUnionCondition (n : ℕ) (H K : TensorValuation (VarNatNegPairCases P)) : Prop :=
  ∀ x : LabelledTensor (VarNatNegPairCases P), (∀ v, (x.y v).depth ≤ n) → H.val x = K.val x

private theorem InsertUnionCondition.matrixIdentity_231 {n : ℕ} {H K : TensorValuation (VarNatNegPairCases P)} (h : InsertUnionCondition n H K) {a b : VarNatNegPairCases P}
    (ha : a.depth ≤ n) (hb : b.depth ≤ n) : H.d a b = K.d a b := by
  simp only [d, g]
  congr 1
  exact h _ fun v => by fin_cases v <;> simp [ha, hb]

private theorem mulIdentity_24 {O : Option MemConstMaxMaxData} (n : ℕ)
    (H : {H : TensorValuation (VarNatNegPairCases P) // H.DepthCondition O}) :
    ∃ K : {H : TensorValuation (VarNatNegPairCases P) // H.DepthCondition O}, InsertUnionCondition n K.1 H.1 ∧
      ∀ a b : VarNatNegPairCases P, max a.depth b.depth = n → ∀ r ∈ Set.Icc (0 : ℝ) 1,
        K.1.d a (.aMemIntermediateField a b r) = r * H.1.d a b ∧ K.1.d (.aMemIntermediateField a b r) b = (1 - r) * H.1.d a b := by
  obtain ⟨G, hG, hGH, hdivImpl⟩ := H.1.comapSubmoduleEqIcc O H.2
  refine ⟨⟨G.comapSubmodule (VarNatNegPairCases.inlBound n), hG.comapSubmodule _⟩, fun x hx => ?_, fun a b hab r hr => ?_⟩
  · have e : VarNatNegPairCases.inlBound n ∘ x.y = Sum.inl ∘ x.y := funext fun v => VarNatNegPairCases.inlBoundEqInl (hx v)
    show G.val _ = _
    rw [e, ← hGH]
    rfl
  have hg : VarNatNegPairCases.inlBound n (.aMemIntermediateField a b r) = .inr (a, b, r) := by
    simp only [VarNatNegPairCases.inlBound]; exact if_neg (by omega)
  simp only [comapSubmoduleIdentity_4, VarNatNegPairCases.inlBoundEqInl (show a.depth ≤ n by omega),
    VarNatNegPairCases.inlBoundEqInl (show b.depth ≤ n by omega), hg]
  exact hdivImpl a b r hr

theorem comapSubmoduleIdentity_61 (O : Option MemConstMaxMaxData) (hF : F.DepthCondition O) :
    ∃ (Q : Type) (G : IccMaxData Q) (i : P → Q), G.toTensorValuation.comapSubmodule i = F ∧ G.toTensorValuation.DepthCondition O := by
  choose R hRA hInsertNotMem using
    fun n (H : {H : TensorValuation (VarNatNegPairCases P) // H.DepthCondition O}) => mulIdentity_24 n H
  let S : ℕ → {H : TensorValuation (VarNatNegPairCases P) // H.DepthCondition O} := fun n =>
    Nat.rec ⟨F.comapSubmodule VarNatNegPairCases.matrixEqCard, hF.comapSubmodule _⟩ R n
  have intermediateFieldAlgebraicNumbers : ∀ n m, n ≤ m → InsertUnionCondition n (S m).1 (S n).1 := by
    intro n m hnm
    induction m, hnm using Nat.le_induction with
    | base => exact fun _ _ => rfl
    | succ m hnm ih =>
      exact fun x hx => (hRA m (S m) x fun v => (hx v).trans hnm).trans (ih x hx)
  have hD : ∀ (x : LabelledTensor (VarNatNegPairCases P)) v, (x.y v).depth ≤ univ.sup fun v => (x.y v).depth :=
    fun x v => le_sup (f := fun v => (x.y v).depth) (mem_univ v)
  have lim : ∀ x : LabelledTensor (VarNatNegPairCases P), Tendsto (fun m => (S m).1.val x) atTop
      (𝓝 ((S (univ.sup fun v => (x.y v).depth)).1.val x)) := fun x =>
    tendsto_const_nhds.congr' <| (eventually_ge_atTop _).mono fun m hm =>
      (intermediateFieldAlgebraicNumbers _ m hm x (hD x)).symm
  obtain ⟨L, basisInProof_18, hLLeM⟩ := existsTendstoNhdsUniqueTendstoConst (fun m => (S m).1) _ lim
  have agree : ∀ k, InsertUnionCondition k L (S k).1 := fun k x hx => by
    rw [basisInProof_18]
    exact (intermediateFieldAlgebraicNumbers _ _ (le_max_left _ k) x (hD x)).symm.trans (intermediateFieldAlgebraicNumbers k _ (le_max_right _ k) x hx)
  refine ⟨VarNatNegPairCases P, ⟨L, VarNatNegPairCases.aMemIntermediateField, fun p q r hr => ?_⟩, VarNatNegPairCases.of, ?_,
    fun O' h => hLLeM O' (.of_forall fun m => (S m).2 O' h)⟩
  · have h := le_max_left p.depth q.depth
    have h' := le_max_right p.depth q.depth
    rw [(agree _).matrixIdentity_231 (h.trans (Nat.le_succ _)) (le_refl (VarNatNegPairCases.aMemIntermediateField p q r).depth),
      (agree _).matrixIdentity_231 (le_refl (VarNatNegPairCases.aMemIntermediateField p q r).depth) (h'.trans (Nat.le_succ _)),
      (agree _).matrixIdentity_231 h h']
    exact hInsertNotMem _ (S _) p q rfl r hr
  · ext x
    show L.val _ = _
    rw [agree 0 _ fun _ => le_rfl]
    rfl

theorem isGaloisLeFinrank : ∃ (Q : Type) (G : IccMaxData Q) (i : P → Q), G.toTensorValuation.comapSubmodule i = F := by
  obtain ⟨Q, G, i, h, -⟩ := F.comapSubmoduleIdentity_61 none (by simp [DepthCondition])
  exact ⟨Q, G, i, h⟩

theorem comapSubmoduleIdentity_43 {O : MemConstMaxMaxData} (hF : F.distLeAdd O) :
    ∃ (Q : Type) (G : IccMaxData Q) (i : P → Q), G.toTensorValuation.comapSubmodule i = F ∧ G.distLeAdd O := by
  obtain ⟨Q, G, i, h, hG⟩ := F.comapSubmoduleIdentity_61 (some O) fun _ h => by cases h; exact hF
  exact ⟨Q, G, i, h, hG O rfl⟩

end TensorValuation

end ArithmeticProofFramework
