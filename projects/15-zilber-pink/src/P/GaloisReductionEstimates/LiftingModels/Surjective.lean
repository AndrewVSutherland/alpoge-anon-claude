module

public import P.PrimeDigitModels.DigitModelConstruction.ZModOnePoint

public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.SpanIdentity

namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.Indep
export _root_.ArithmeticProofFramework.ResidueGeometry.Indep (mono symm)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.Indep
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
export _root_.ArithmeticProofFramework.ResidueGeometry (matrixConditionMembership bijectiveGtZMod spanEqZero_3 spanIdentity_4 polynomialIdentityEqZMod iffCardSubmoduleIndep)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
open _root_.ArithmeticProofFramework _root_.ArithmeticProofFramework.ResidueGeometry

open RadialMetricAction IsCompleteCAT0

section ArithmeticRelativeFormCarrier

variable {τ Γ Δ Θ : Type} [Fintype τ] [DecidableEq τ] [Fintype Γ] {e : τ → MixedSampleSpace → Γ}

omit [Fintype τ] [DecidableEq τ] in
theorem IsUniformLocal.surjective {Z : MixedSampleSpace → Γ} (h : IsUniformLocal Z) : Function.Surjective Z := fun c => by
  by_contra hc
  have h0 := h.2 c
  simp [eventProbability, not_exists.1 hc] at h0
  exact Nat.cast_ne_zero.2 (Fintype.card_pos_iff.2 ⟨c⟩).ne' h0.symm

omit [Fintype τ] [DecidableEq τ] in
theorem IsUniformLocal.surjectiveHasRightInverse {Z Z' : MixedSampleSpace → Γ} (h : IsUniformLocal Z) (e : ∀ ω ω', Z ω = Z ω' ↔ Z' ω = Z' ω') :
    IsUniformLocal Z' := by
  have hs := h.surjective
  let f : Γ → Γ := fun c => Z' (hs c).choose
  have hf : ∀ ω, f (Z ω) = Z' ω := fun ω => (e _ _).1 (hs (Z ω)).choose_spec
  have hinj : Function.Injective f := fun a b hab => by
    simpa only [(hs a).choose_spec, (hs b).choose_spec] using (e _ _).2 hab
  simpa [hf] using ExportDependsOnTheory.submoduleIndep h (Equiv.ofBijective f hinj.bijective_of_finite)

theorem zModGt_3 (he : IsUniformLocal fun ω a => e a ω) (P : τ → Prop) [DecidablePred P] :
    IsUniformLocal (pairVariables (fun ω (a : {a // P a}) => e a ω) fun ω (a : {a // ¬P a}) => e a ω) :=
  ExportDependsOnTheory.submoduleIndep he (Equiv.piEquivPiSubtypeProd P fun _ => Γ)

theorem indepGt_3 (he : IsUniformLocal fun ω a => e a ω) (P : τ → Prop) {Z : MixedSampleSpace → Δ} {Z' : MixedSampleSpace → Θ}
    (hZImpl : ∀ ω ω', (∀ a, P a → e a ω = e a ω') → Z ω = Z ω')
    (hZ' : ∀ ω ω', (∀ a, ¬P a → e a ω = e a ω') → Z' ω = Z' ω') : Indep Z Z' := by
  classical
  exact Indep.mono (indepIff.1 (zModGt_3 he P)).2.2
    (fun ω ω' hw => hZImpl ω ω' fun a ha => congrFun hw ⟨a, ha⟩)
    fun ω ω' hw => hZ' ω ω' fun a ha => congrFun hw ⟨a, ha⟩

omit [Fintype τ] [DecidableEq τ] in
theorem coordGt_2 {E₁ E₂ : MixedSampleSpace → Γ} : (IsUniformLocal fun ω α => ![E₁, E₂] α ω) ↔ IsUniformLocal (pairVariables E₁ E₂) := by
  refine ⟨fun h => ExportDependsOnTheory.submoduleIndep h (finTwoArrowEquiv Γ), fun h => ?_⟩
  convert ExportDependsOnTheory.submoduleIndep h (finTwoArrowEquiv Γ).symm using 2 with ω
  simp [funext_iff, Fin.forall_fin_two]

variable {K : Type} [Field K] {W : GaussianGeometry K} [W.IsDense]

theorem spanIdentity_18 (he : IsUniformLocal fun ω a => e a ω) (s : Finset τ) {Z : MixedSampleSpace → Δ}
    (hZImpl : ∀ ω ω', Z ω = Z ω' ↔ ∀ a ∈ s, e a ω = e a ω') :
    entropyFiltration W Z = boxSum s fun a => entropyFiltration W (e a) := by
  classical
  obtain ⟨𝒦, hK, hx, -⟩ := matrixConditionMembership (iffCardSubmoduleIndep.1 he).2 (x := fun a => entropyFiltration W (e a))
    fun a => ⟨matrixCondition ((iffCardSubmoduleIndep.1 he).1 a).1, submoduleMatrix_3 ((iffCardSubmoduleIndep.1 he).1 a).1⟩
  induction s using Finset.induction_on generalizing Δ with
  | empty =>
    rw [spanEqZero_3 (by simp), leAntisymmSetoidBoundEq (Z' := fun _ : MixedSampleSpace => ())
      (fun ω ω' _ => (hZImpl ω ω').2 (by simp)) (fun _ _ _ => rfl), valueEqZero_20]
  | insert a s ha ih =>
    rw [spanIdentity_4 hK ha fun i _ => hx i, ← ih (Z := fun ω (b : s) => e b ω)
      (fun ω ω' => by simp [funext_iff]), ← (entropyFiltration_pair_and_orthogonal_of_indep (indepGt_3 he (· = a) (Z := e a)
      (Z' := fun ω (b : s) => e b ω) (fun ω ω' h => h a rfl)
      fun ω ω' h => funext fun b => h b (by rintro rfl; exact ha b.2))).1]
    exact leAntisymmSetoidBoundEq (fun ω ω' h => by simp_all [funext_iff]) fun ω ω' h => by simp_all

omit [Fintype τ] [DecidableEq τ] [Fintype Γ] in
theorem matrixIdentity_19 {Z : MixedSampleSpace → Δ} {Z' : MixedSampleSpace → Θ} (h : Indep Z Z') {y : W.M.F} (hy : IsFixedByStabilizer Z y) :
    conePairing y (entropyFiltration W (pairVariables Z Z')) = conePairing y (entropyFiltration W Z) ∧ conePairing y (entropyFiltration W Z') = 0 := by
  refine ⟨?_, by rw [matrixIdentity]; exact matrixEqZero_3 (Indep.symm h) (matrixCondition h.2.1) (submoduleMatrix_3 h.2.1) hy⟩
  obtain ⟨-, hip, -⟩ := distIdentity_2 (Indep.symm h) (x := entropyFiltration W Z') (x' := 0) (y := entropyFiltration W Z) (y' := y)
    (matrixCondition h.2.1) (fun _ _ => by rw [matrixIdentity, matrixEqZero])
    (by simpa using matrixCondition h.2.1) (submoduleMatrix_3 h.2.1) (fun g _ => valueEqZero_4 g) (submoduleMatrix_3 h.1) hy
  rw [boxMidIdentityEq 0 y, boxEqTop, matrixEqZero, zero_add] at hip
  rw [(entropyFiltration_pair_and_orthogonal_of_indep h).1, boxMidIdentityEq, matrixIdentity, hip, matrixIdentity]

end ArithmeticRelativeFormCarrier

section Frames

variable {p : ℕ} [Fact p.Prime] {σ : Type} [Fintype σ] {n : ℕ}

private theorem powIff_23 (p a b : ℕ) :
    ∀ i : ℕ, a % p ^ i = b % p ^ i ↔ ∀ k < i, a / p ^ k % p = b / p ^ k % p
  | 0 => by simp [Nat.mod_one]
  | i + 1 => by
    have hd := pow_dvd_pow p i.le_succ
    rw [Nat.forall_lt_succ_right, ← powIff_23 p a b i]
    refine ⟨fun h => ⟨?_, ?_⟩, fun ⟨h1, h2⟩ => by rw [Nat.mod_pow_succ, Nat.mod_pow_succ, h1, h2]⟩
    · rw [← Nat.mod_mod_of_dvd a hd, h, Nat.mod_mod_of_dvd b hd]
    · rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self b, ← pow_succ, h]

theorem polynomialIdentityIffZMod_2 {i : ℕ} (hi : i ≤ n) (x y : ZMod (p ^ n)) :
    lowDigits p i x = lowDigits p i y ↔ ∀ k < i, digitAt p k x = digitAt p k y := by
  simp only [lowDigits, digitAt, ZMod.natCast_eq_natCast_iff']
  exact powIff_23 p x.val y.val i

def submoduleZMod_33 (a : σ → ZMod (p ^ n)) (E : σ → MixedSampleSpace → ZMod (p ^ n)) : MixedSampleSpace → ZMod (p ^ n) := fun ω =>
  (Equiv.ofBijective _ (bijectiveGtZMod n)).symm fun i : Fin n => submoduleZMod_14 i a E ω

theorem zModEqSubmoduleZMod (a : σ → ZMod (p ^ n)) (E : σ → MixedSampleSpace → ZMod (p ^ n)) {i : ℕ} (hi : i < n) :
    digitAt p i ∘ submoduleZMod_33 a E = submoduleZMod_14 i a E :=
  funext fun ω => congrFun ((Equiv.ofBijective _ (bijectiveGtZMod (p := p) n)).apply_symm_apply
    (fun j : Fin n => submoduleZMod_14 j a E ω)) ⟨i, hi⟩

def PolynomialIdentityCondition_2 (E L : σ → MixedSampleSpace → ZMod (p ^ n)) : Prop := ∀ i ≤ n, ∀ ω ω',
  (∀ α, lowDigits p i (E α ω) = lowDigits p i (E α ω')) ↔ ∀ α, lowDigits p i (L α ω) = lowDigits p i (L α ω')

variable [DecidableEq σ] {E L : σ → MixedSampleSpace → ZMod (p ^ n)}

omit [Fintype σ] [DecidableEq σ] in
theorem PolynomialIdentityCondition_2.cardEqLinearMap (h : PolynomialIdentityCondition_2 E L) (ω ω' : MixedSampleSpace) :
    (fun α => E α ω) = (fun α => E α ω') ↔ (fun α => L α ω) = fun α => L α ω' := by
  simpa only [polynomialIdentityEqX, funext_iff] using h n le_rfl ω ω'

theorem PolynomialIdentityCondition_2.valuationIdentity_2 (h : PolynomialIdentityCondition_2 E L) (hE : IsUniformLocal fun ω α => E α ω) : IsUniformLocal fun ω α => L α ω :=
  hE.surjectiveHasRightInverse h.cardEqLinearMap

theorem mapSumMapMulGt (E : σ → MixedSampleSpace → ZMod (p ^ n)) {g : Matrix σ σ (ZMod (p ^ n))} (hg : IsUnit g) :
    PolynomialIdentityCondition_2 E fun α => natDegreeNeEval (g α) E := by
  intro i hi ω ω'
  set M := (ZMod.castHom (pow_dvd_pow p hi) (ZMod (p ^ i))).mapMatrix g
  have key : ∀ ω, (fun α => lowDigits p i (natDegreeNeEval (g α) E ω)) = M.mulVec fun β => lowDigits p i (E β ω) := by
    intro ω; funext α
    simp only [natDegreeNeEval, polynomialIdentityEqZMod hi, map_sum, map_mul, M, Matrix.mulVec, dotProduct, RingHom.mapMatrix_apply,
      Matrix.map_apply]
  beta_reduce
  rw [← funext_iff, ← funext_iff, key, key, (Matrix.mulVec_injective_of_isUnit (hg.map _)).eq_iff]

theorem zModIdentity_12 (x : ZMod (p ^ (n + 1))) :
    digitAt p 0 x = ZMod.castHom (dvd_pow_self p n.succ_ne_zero) (ZMod p) x := by
  rw [ZMod.castHom_apply, ZMod.cast_eq_val, digitAt, pow_zero, Nat.div_one]

theorem submoduleZModGt_4 (E : σ → MixedSampleSpace → ZMod (p ^ (n + 1))) {g : Matrix σ σ (ZMod (p ^ (n + 1)))}
    (hg : IsUnit g) :
    PolynomialIdentityCondition_2 E fun α => submoduleZMod_33 (g α) E := by
  intro i hi ω ω'
  set M := (ZMod.castHom (dvd_pow_self p n.succ_ne_zero) (ZMod p)).mapMatrix g
  have key : ∀ k < n + 1, ∀ ω,
      (fun α => digitAt p k (submoduleZMod_33 (g α) E ω)) = M.mulVec fun β => digitAt p k (E β ω) := by
    intro k hk ω; funext α
    rw [← Function.comp_apply (f := digitAt p k), zModEqSubmoduleZMod _ _ hk]
    simp only [submoduleZMod_14, natDegreeNeEval, Matrix.mulVec, dotProduct, M, RingHom.mapMatrix_apply, Matrix.map_apply,
      Function.comp, zModIdentity_12]
  have hk : ∀ k < i, ((∀ α, digitAt p k (submoduleZMod_33 (g α) E ω) = digitAt p k (submoduleZMod_33 (g α) E ω')) ↔
      ∀ β, digitAt p k (E β ω) = digitAt p k (E β ω')) := fun k hki => by
    rw [← funext_iff, ← funext_iff, key k (hki.trans_le hi), key k (hki.trans_le hi)]
    exact (Matrix.mulVec_injective_of_isUnit (hg.map _)).eq_iff
  beta_reduce
  simp only [polynomialIdentityIffZMod_2 hi]
  exact ⟨fun hE α k hki => (hk k hki).2 (fun β => hE β k hki) α,
    fun hL α k hki => (hk k hki).1 (fun β => hL β k hki) α⟩

theorem zModGt (hE : IsUniformLocal fun ω α => E α ω) :
    IsUniformLocal fun ω (a : σ × Fin n) => (digitAt p a.2 ∘ E a.1) ω :=
  ExportDependsOnTheory.submoduleIndep hE ((Equiv.piCongrRight fun _ =>
    Equiv.ofBijective _ (bijectiveGtZMod (p := p) n)).trans (Equiv.curry _ _ _).symm)

end Frames

end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
