module
public import P.SzpiroConjecture.NewformLevels.CorollariesCondition

@[expose] public section

namespace Corollaries

open AbcStatement Real UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm Manifold

private def PeriodicOfComplexCondition (F : ℍ → ℂ) : Prop :=
  Function.Periodic (F ∘ ofComplex) 1 ∧ MDifferentiable 𝓘(ℂ) 𝓘(ℂ) F ∧ IsBoundedAtImInfty F

private lemma PeriodicOfComplexCondition.add {F G : ℍ → ℂ} (hF : PeriodicOfComplexCondition F) (hG : PeriodicOfComplexCondition G) :
    PeriodicOfComplexCondition (F + G) :=
  ⟨hF.1.add hG.1, hF.2.1.add hG.2.1, hF.2.2.add hG.2.2⟩

private lemma PeriodicOfComplexCondition.smulZeroCastInjectiveEq {F : ℍ → ℂ} (c : ℂ) (hF : PeriodicOfComplexCondition F) :
    PeriodicOfComplexCondition (c • F) := by
  refine ⟨fun z ↦ ?_, hF.2.1.const_smul c, hF.2.2.const_smul_left c⟩
  simpa using congrArg (c * ·) (hF.1 z)

private lemma PeriodicOfComplexCondition.mprInProof {ι : Type*} (s : Finset ι) {F : ι → ℍ → ℂ}
    (hF : ∀ i ∈ s, PeriodicOfComplexCondition (F i)) : PeriodicOfComplexCondition (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨fun _ ↦ rfl, mdifferentiable_const, zero_form_isBoundedAtImInfty⟩
  | insert i t hi IH =>
    rw [Finset.sum_insert hi]
    exact (hF i (Finset.mem_insert_self i t)).add
      (IH fun j hj ↦ hF j (Finset.mem_insert_of_mem hj))

private lemma PeriodicOfComplexCondition.hasSumQExpansion {F : ℍ → ℂ} (hF : PeriodicOfComplexCondition F) (τ : ℍ) :
    HasSum (fun n ↦ (qExpansion 1 F).coeff n * Function.Periodic.qParam 1 τ ^ n) (F τ) := by
  simpa [smul_eq_mul] using τ.hasSum_qExpansion one_pos hF.1 hF.2.1 hF.2.2

private lemma PeriodicOfComplexCondition.coeffIdentity_5 {F : ℍ → ℂ} {c : ℕ → ℂ} (hF : PeriodicOfComplexCondition F)
    (hc : ∀ τ : ℍ, HasSum (fun n ↦ c n * Function.Periodic.qParam 1 τ ^ n) (F τ)) (n : ℕ) :
    (qExpansion 1 F).coeff n = c n := by
  let G : C(ℍ, ℂ) := ⟨F, hF.2.1.continuous⟩
  exact (UpperHalfPlane.qExpansion_coeff_unique (f := G) one_pos
    (analyticAt_cuspFunction_zero one_pos hF.1 hF.2.1 hF.2.2)
    (fun τ ↦ by simpa [G, smul_eq_mul] using hc τ) n).symm

private lemma PeriodicOfComplexCondition.ext {F G : ℍ → ℂ} (hF : PeriodicOfComplexCondition F) (hG : PeriodicOfComplexCondition G)
    (h : ∀ n, (qExpansion 1 F).coeff n = (qExpansion 1 G).coeff n) : F = G := by
  funext τ
  exact (hF.hasSumQExpansion τ).unique (by simpa [h] using hG.hasSumQExpansion τ)

private lemma PeriodicOfComplexCondition.qExpansionIdentity {ι : Type*} (s : Finset ι) (w : ι → ℂ) {F : ι → ℍ → ℂ}
    (hF : ∀ i ∈ s, PeriodicOfComplexCondition (F i)) (n : ℕ) :
    (qExpansion 1 (∑ i ∈ s, w i • F i)).coeff n = ∑ i ∈ s, w i * (qExpansion 1 (F i)).coeff n := by
  refine PeriodicOfComplexCondition.coeffIdentity_5 (c := fun n ↦ ∑ i ∈ s, w i * (qExpansion 1 (F i)).coeff n)
    (PeriodicOfComplexCondition.mprInProof s fun i hi ↦ (hF i hi).smulZeroCastInjectiveEq (w i)) (fun τ ↦ ?_) n
  have := hasSum_sum fun i hi ↦ ((hF i hi).hasSumQExpansion τ).mul_left (w i)
  simpa [Finset.sum_apply, Finset.sum_mul, mul_assoc] using this

private lemma subgroupStrictPeriods_2 {M : ℕ} (f : CuspForm (Gamma0 M) 2) : PeriodicOfComplexCondition f := by
  have h1 : (1 : ℝ) ∈ (Gamma0 M : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by simp
  have : Fact (IsCusp OnePoint.infty (Gamma0 M : Subgroup (GL (Fin 2) ℝ))) :=
    ⟨Subgroup.isCusp_of_mem_strictPeriods one_pos h1⟩
  exact ⟨SlashInvariantFormClass.periodic_comp_ofComplex f h1, ModularFormClass.holo f,
    ModularFormClass.bdd_at_infty f⟩

private lemma hasSumEqPeriodic_3 {M h : ℕ} {f : CuspForm (Gamma0 M) 2} {a : ℕ → ℤ}
    (hf : QExpansionCoeffCondition f a) (x : ZMod h) (τ : ℍ) :
    HasSum (fun n : ℕ ↦ (if (n : ZMod h) = x then (a n : ℂ) else 0) *
      Function.Periodic.qParam 1 τ ^ n) (zModPeriodic a h x τ) := by
  have hs : Summable fun n : ℕ ↦ (a n : ℂ) * Function.Periodic.qParam 1 τ ^ n := by
    have hc : ∀ n, (qExpansion 1 f).coeff n = a n := hf
    simpa [hc] using ((subgroupStrictPeriods_2 f).hasSumQExpansion τ).summable
  have hi := hs.indicator {n : ℕ | (n : ZMod h) = x}
  have he : ({n : ℕ | (n : ZMod h) = x}.indicator fun n : ℕ ↦
      (a n : ℂ) * Function.Periodic.qParam 1 τ ^ n) = fun n : ℕ ↦
      (if (n : ZMod h) = x then (a n : ℂ) else 0) * Function.Periodic.qParam 1 τ ^ n := by
    funext n
    by_cases hn : (n : ZMod h) = x <;> simp [Set.indicator, hn]
  rw [he] at hi
  convert hi.hasSum using 1
  unfold zModPeriodic
  congr 1
  funext n
  split_ifs <;> simp

private lemma powEqMul_18 (c k : ℕ) : matrixDetFinTwo c ^ k = matrixDetFinTwo (k * c) := by
  induction k with
  | zero => rw [pow_zero]; ext i j; fin_cases i <;> fin_cases j <;> simp [matrixDetFinTwo]
  | succ k ih =>
    rw [pow_succ, ih]
    refine Subtype.ext ?_
    rw [Matrix.SpecialLinearGroup.coe_mul]
    simp only [matrixDetFinTwo, Matrix.SpecialLinearGroup.coe_mk]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, add_mul]

private lemma matrixIdentity_1071 (γ : SL(2, ℤ)) (i j : Fin 2) :
    (Matrix.SpecialLinearGroup.mapGL ℝ γ : Matrix (Fin 2) (Fin 2) ℝ) i j =
      (((γ : Matrix (Fin 2) (Fin 2) ℤ) i j : ℤ) : ℝ) :=
  rfl

private lemma slashActionSlashMulEq_2 {M : ℕ} (f : CuspForm (Gamma0 M) 2) (g X : GL (Fin 2) ℝ)
    (γ : SL(2, ℤ)) (hγ : γ ∈ Gamma0 M)
    (h : Matrix.SpecialLinearGroup.mapGL ℝ γ * g = g * X) :
    (f : ℍ → ℂ) ∣[(2 : ℤ)] (g * X) = (f : ℍ → ℂ) ∣[(2 : ℤ)] g := by
  rw [← h, SlashAction.slash_mul,
    SlashInvariantFormClass.slash_action_eq f _ (Subgroup.mem_map_of_mem _ hγ)]

private lemma matrixIdentity_1100 (a b c d : ℤ) (h : a * d - b * c = 1) :
    ∃ γ : SL(2, ℤ), (γ : Matrix (Fin 2) (Fin 2) ℤ) = !![a, b; c, d] :=
  ⟨⟨!![a, b; c, d], by simp [Matrix.det_fin_two, h]⟩, rfl⟩

private lemma matrixIdentity_1309 (c : ℕ) :
    (matrixDetFinTwo c : Matrix (Fin 2) (Fin 2) ℤ) = !![1, 0; (c : ℤ), 1] :=
  rfl

open Matrix.GeneralLinearGroup Matrix.SpecialLinearGroup in
private lemma mapGLEqUpperRightHom (h m k i : ℕ) (hh : h ≠ 0) :
    ∃ γ ∈ Gamma0 (h ^ 3 * m), mapGL ℝ γ *
      (upperRightHom ((i : ℝ) / h) * mapGL ℝ (matrixDetFinTwo (k * (h ^ 2 * m)))) =
      (upperRightHom ((i : ℝ) / h) * mapGL ℝ (matrixDetFinTwo (k * (h ^ 2 * m)))) *
        upperRightHom 1 := by
  obtain ⟨γ, hγ⟩ := matrixIdentity_1100
    (1 - (k * (h ^ 2 * m) : ℤ) - (k * (h ^ 2 * m) : ℤ) * (i * k * h * m))
    ((1 + (i * k * h * m : ℤ)) ^ 2) (-(k * (h ^ 2 * m) : ℤ) ^ 2)
    (1 + (k * (h ^ 2 * m) : ℤ) + (k * (h ^ 2 * m) : ℤ) * (i * k * h * m)) (by ring)
  refine ⟨γ, Gamma0_mem.mpr ((CharP.intCast_eq_zero_iff (ZMod _) _ _).mpr ?_), ?_⟩
  · rw [hγ]
    exact ⟨-(k ^ 2 * h * m : ℤ), by simp; ring⟩
  · have hh' : (h : ℝ) ≠ 0 := by exact_mod_cast hh
    refine Units.ext ?_
    ext a b
    simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, matrixIdentity_1071, hγ,
      matrixIdentity_1309, upperRightHom_apply]
    fin_cases a <;> fin_cases b <;> simp <;> field_simp <;> ring

open Matrix.GeneralLinearGroup Matrix.SpecialLinearGroup in
private lemma mapGLEqUpperRightHom_2 (h m i : ℕ) (hh : h ≠ 0) :
    ∃ γ ∈ Gamma0 (h ^ 3 * m), mapGL ℝ γ * upperRightHom ((i : ℝ) / h) =
      upperRightHom ((i : ℝ) / h) * mapGL ℝ (matrixDetFinTwo (h ^ 3 * m)) := by
  obtain ⟨γ, hγ⟩ := matrixIdentity_1100 (1 + (i * h ^ 2 * m : ℤ)) (-(i ^ 2 * h * m : ℤ))
    (h ^ 3 * m : ℤ) (1 - (i * h ^ 2 * m : ℤ)) (by ring)
  refine ⟨γ, Gamma0_mem.mpr ((CharP.intCast_eq_zero_iff (ZMod _) _ _).mpr ?_), ?_⟩
  · rw [hγ]
    exact ⟨1, by simp⟩
  · have hh' : (h : ℝ) ≠ 0 := by exact_mod_cast hh
    refine Units.ext ?_
    ext a b
    simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, matrixIdentity_1071, hγ,
      matrixIdentity_1309, upperRightHom_apply]
    fin_cases a <;> fin_cases b <;> simp <;> field_simp <;> ring

private lemma matrixIdentity_1319 (F : ℍ → ℂ) (γ : SL(2, ℤ)) :
    F ∣[(2 : ℤ)] γ = F ∣[(2 : ℤ)] Matrix.SpecialLinearGroup.mapGL ℝ γ :=
  rfl

private lemma matrixIdentity_1166 (F : ℍ → ℂ) (s : ℝ) (τ : ℍ) :
    (F ∣[(2 : ℤ)] Matrix.GeneralLinearGroup.upperRightHom s) τ = F (s +ᵥ τ) := by
  have : Matrix.GeneralLinearGroup.upperRightHom s • τ = s +ᵥ τ := by
    ext
    simp [σ, num, denom, coe_vadd, UpperHalfPlane.coe_smul, add_comm]
  rw [ModularForm.slash_apply, this]
  simp [σ, denom, Matrix.GeneralLinearGroup.val_det_apply]

open Matrix.GeneralLinearGroup Matrix.SpecialLinearGroup in
private lemma isCuspUpperRightHom (N : ℕ) [NeZero N] (r : ℚ) (γ : SL(2, ℤ)) :
    IsCusp ((upperRightHom (r : ℝ) * mapGL ℝ γ) • OnePoint.infty)
      (Gamma0 N : Subgroup (GL (Fin 2) ℝ)) := by
  rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z, isCusp_SL2Z_iff]
  refine ⟨(upperRightHom r * mapGL ℚ γ) • OnePoint.infty, ?_⟩
  rw [← Rat.coe_castHom, OnePoint.map_smul, OnePoint.map_infty, map_mul]
  congr 2
  · refine Units.ext ?_
    ext a b
    fin_cases a <;> fin_cases b <;> simp
  · rw [← (Rat.castHom ℝ).algebraMap_toAlgebra, map_mapGL]

open Matrix.GeneralLinearGroup Matrix.SpecialLinearGroup in
private lemma upperRightHomDivisibility {h m : ℕ} (hh : h ≠ 0) (hm : m ≠ 0)
    (f : CuspForm (Gamma0 (h ^ 3 * m)) 2) (k i : ℕ) :
    PeriodicOfComplexCondition ((f : ℍ → ℂ) ∣[(2 : ℤ)]
      (upperRightHom ((i : ℝ) / h) * mapGL ℝ (matrixDetFinTwo (k * (h ^ 2 * m))))) := by
  have : NeZero (h ^ 3 * m) := ⟨by positivity⟩
  refine ⟨UpperHalfPlane.periodic_comp_ofComplex fun τ ↦ ?_,
    (ModularFormClass.holo f).slash 2 _, ?_⟩
  · obtain ⟨γ, hγ, hconj⟩ := mapGLEqUpperRightHom h m k i hh
    refine (matrixIdentity_1166 _ 1 τ).symm.trans ?_
    rw [← SlashAction.slash_mul, slashActionSlashMulEq_2 f _ _ γ hγ hconj]
  · have hc := isCuspUpperRightHom (h ^ 3 * m) ((i : ℚ) / h) (matrixDetFinTwo (k * (h ^ 2 * m)))
    push_cast at hc
    exact ((CuspFormClass.zero_at_cusps f hc) _ rfl).isBoundedAtImInfty

private lemma periodicIdentity_4 {h : ℕ} [NeZero h] (j : ZMod h) (τ : ℍ) (n : ℕ) :
    Function.Periodic.qParam 1 (((j.val : ℝ) / h +ᵥ τ : ℍ) : ℂ) ^ n =
      Function.Periodic.qParam 1 τ ^ n * ZMod.stdAddChar ((n : ZMod h) * j) := by
  have hj : ((n : ZMod h) * j) = (((n * j.val : ℕ) : ℤ) : ZMod h) := by
    push_cast
    rw [ZMod.natCast_zmod_val]
  have hh : (h : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne h
  rw [hj, ZMod.stdAddChar_coe, Function.Periodic.qParam, Function.Periodic.qParam,
    UpperHalfPlane.coe_vadd, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1
  push_cast
  field_simp
  ring

private lemma matrixDivisibility_2 {M h : ℕ} [NeZero h] {f : CuspForm (Gamma0 M) 2} {a : ℕ → ℤ}
    (hf : QExpansionCoeffCondition f a) (x : ZMod h) :
    zModPeriodic a h x = (h : ℂ)⁻¹ • ∑ j : ZMod h, ZMod.stdAddChar (-(x * j)) •
      ((f : ℍ → ℂ) ∣[(2 : ℤ)] Matrix.GeneralLinearGroup.upperRightHom ((j.val : ℝ) / h)) := by
  funext τ
  have hh : (h : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne h
  refine (hasSumEqPeriodic_3 hf x τ).unique ?_
  simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul, matrixIdentity_1166]
  have H : ∀ j : ZMod h, HasSum (fun n : ℕ ↦ ZMod.stdAddChar (-(x * j)) *
      ((a n : ℂ) * Function.Periodic.qParam 1 τ ^ n * ZMod.stdAddChar ((n : ZMod h) * j)))
      (ZMod.stdAddChar (-(x * j)) * f ((j.val : ℝ) / h +ᵥ τ)) := by
    intro j
    refine HasSum.mul_left _ ?_
    convert (subgroupStrictPeriods_2 f).hasSumQExpansion ((j.val : ℝ) / h +ᵥ τ) using 1
    funext n
    rw [hf n, periodicIdentity_4, mul_assoc]
  convert (hasSum_sum fun j _ ↦ H j).mul_left (h : ℂ)⁻¹ using 1
  funext n
  have key : ∑ j : ZMod h, ZMod.stdAddChar (-(x * j)) *
      ((a n : ℂ) * Function.Periodic.qParam 1 τ ^ n * ZMod.stdAddChar ((n : ZMod h) * j)) =
      (a n : ℂ) * Function.Periodic.qParam 1 τ ^ n *
        ∑ j : ZMod h, ZMod.stdAddChar (j * ((n : ZMod h) - x)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show j * ((n : ZMod h) - x) = -(x * j) + (n : ZMod h) * j by ring,
      AddChar.map_add_eq_mul]
    ring
  rw [key, AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar h), ZMod.card]
  by_cases hn : (n : ZMod h) = x
  · simp [hn]
    field_simp
  · simp [hn, sub_eq_zero]

private lemma powIdentity_593 {h : ℕ} (m : ℕ) (hh : h ≠ 0) : h ^ 3 * m / h = h ^ 2 * m := by
  rw [show h ^ 3 * m = h * (h ^ 2 * m) by ring, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hh)]

private lemma powDivisibility_31 {M h : ℕ} [NeZero h] {f : CuspForm (Gamma0 M) 2}
    {a : ℕ → ℤ} (hM : 1 ≤ M) (hh : h ^ 3 ∣ M) (hf : QExpansionCoeffCondition f a) (x : ZMod h) (k : ℕ) :
    PeriodicOfComplexCondition (zModPeriodic a h x ∣[(2 : ℤ)] (matrixDetFinTwo (M / h) ^ k)) := by
  obtain ⟨m, rfl⟩ := hh
  have listHeightLog : h ≠ 0 := NeZero.ne h
  have hm : m ≠ 0 := by rintro rfl; simp at hM
  rw [powIdentity_593 m listHeightLog, powEqMul_18, matrixDivisibility_2 hf, ModularForm.SL_smul_slash,
    SlashAction.sum_slash]
  refine PeriodicOfComplexCondition.smulZeroCastInjectiveEq _ (PeriodicOfComplexCondition.mprInProof _ fun j _ ↦ ?_)
  rw [ModularForm.SL_smul_slash, matrixIdentity_1319, ← SlashAction.slash_mul]
  exact PeriodicOfComplexCondition.smulZeroCastInjectiveEq _ (upperRightHomDivisibility listHeightLog hm f k j.val)

private lemma powIdentity_1101 {M h : ℕ} [NeZero h] {f : CuspForm (Gamma0 M) 2}
    {a : ℕ → ℤ} (hM : 1 ≤ M) (hh : h ^ 3 ∣ M) (hf : QExpansionCoeffCondition f a) (x : ZMod h) :
    zModPeriodic a h x ∣[(2 : ℤ)] (matrixDetFinTwo (M / h) ^ h) = zModPeriodic a h x := by
  obtain ⟨m, rfl⟩ := hh
  have listHeightLog : h ≠ 0 := NeZero.ne h
  rw [powIdentity_593 m listHeightLog, powEqMul_18, matrixDivisibility_2 hf, ModularForm.SL_smul_slash,
    SlashAction.sum_slash]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [ModularForm.SL_smul_slash, matrixIdentity_1319, ← SlashAction.slash_mul]
  obtain ⟨γ, hγ, hconj⟩ := mapGLEqUpperRightHom_2 h m j.val listHeightLog
  rw [show h * (h ^ 2 * m) = h ^ 3 * m by ring, slashActionSlashMulEq_2 f _ _ γ hγ hconj]

private lemma mulEqZero_59 (hgood : PrimePrimeConditionCondition_2) (hsq : PrimePrimeConditionCondition)
    {W : WeierstrassCurve ℤ} {a : ℕ → ℤ} {M p : ℕ} (hE : PrimeCardZModCondition W a)
    (hL : PrimeCondition_22 a M) (hp : p.Prime) (hp2 : p ^ 2 ∣ M) (n : ℕ) : a (p * n) = 0 := by
  obtain ⟨-, -, squarefreeInProof_10⟩ := hE
  by_cases hΔ : (p : ℤ) ∣ W.Δ
  · have hrel : ∀ n, a (p * n) = cardZMod W p * a n := fun n ↦ by
      rw [squarefreeInProof_10 p n hp]; simp [corollariesInProof_16, hΔ]
    by_cases he : cardZMod W p = 0
    · rw [hrel, he, zero_mul]
    · exact absurd hp2 (hsq a M p (cardZMod W p) hp hL he hrel)
  · have hrel : ∀ n, a (p * n) = cardZMod W p * a n -
        if p ∣ n then (p : ℤ) * a (n / p) else 0 := fun n ↦ by
      rw [squarefreeInProof_10 p n hp]; simp [corollariesInProof_16, hΔ]
    exact absurd (dvd_trans (dvd_pow_self p two_ne_zero) hp2)
      (hgood a M p (cardZMod W p) hp hL hrel)

private lemma mulEqCardZMod (hgood : PrimePrimeConditionCondition_2) (hdvd : CuspFormPrimeCondition)
    {W : WeierstrassCurve ℤ} {a : ℕ → ℤ} {M : ℕ} (hE : PrimeCardZModCondition W a)
    (hL : PrimeCondition_22 a M) (l : ℕ) (hl : l.Prime) (n : ℕ) :
    a (l * n) = cardZMod W l * a n - if l ∣ n ∧ ¬ l ∣ M then (l : ℤ) * a (n / l) else 0 := by
  obtain ⟨-, ha1Impl, squarefreeInProof_10⟩ := hE
  obtain ⟨f, hf⟩ := hL.2.1
  by_cases hΔ : (l : ℤ) ∣ W.Δ
  · have hMDivisibility_2 : l ∣ M := hdvd M l f a (cardZMod W l) hl hf (by rw [ha1Impl]; exact one_ne_zero)
      fun n ↦ by rw [squarefreeInProof_10 l n hl]; simp [corollariesInProof_16, hΔ]
    rw [squarefreeInProof_10 l n hl]; simp [corollariesInProof_16, hΔ, hMDivisibility_2]
  · have hMDivisibility_2 : ¬ l ∣ M := hgood a M l (cardZMod W l) hl hL
      fun n ↦ by rw [squarefreeInProof_10 l n hl]; simp [corollariesInProof_16, hΔ]
    rw [squarefreeInProof_10 l n hl]; simp [corollariesInProof_16, hΔ, hMDivisibility_2]

private lemma bEqD {p M : ℕ} (hp : p.Prime) (e : ℕ → ℤ) {b d : ℕ → ℂ}
    (hb0Impl : b 0 = 0) (hd0Impl : d 0 = 0) (hbpImpl : ∀ n, b (p * n) = 0) (hdpImpl : ∀ n, d (p * n) = 0)
    (hb : ∀ l, l.Prime → l ≠ p → ∀ n,
      b (l * n) = e l * b n - if l ∣ n ∧ ¬ l ∣ M then (l : ℂ) * b (n / l) else 0)
    (hd : ∀ l, l.Prime → l ≠ p → ∀ n,
      d (l * n) = e l * d n - if l ∣ n ∧ ¬ l ∣ M then (l : ℂ) * d (n / l) else 0)
    (h1 : b 1 = d 1) : b = d := by
  funext n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.lt_or_ge n 2 with hn | hn
    · interval_cases n
      · rw [hb0Impl, hd0Impl]
      · exact h1
    · by_cases hpn : p ∣ n
      · obtain ⟨m, rfl⟩ := hpn
        rw [hbpImpl, hdpImpl]
      · obtain ⟨l, hl, hln⟩ := Nat.exists_prime_and_dvd (show n ≠ 1 by omega)
        have hlpImpl : l ≠ p := by rintro rfl; exact hpn hln
        obtain ⟨m, rfl⟩ := hln
        have hm : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; omega)
        have hml : m < l * m := by have := hl.two_le; nlinarith
        rw [hb l hl hlpImpl m, hd l hl hlpImpl m, ih m hml]
        split_ifs
        · rw [ih (m / l) (lt_of_le_of_lt (Nat.div_le_self _ _) hml)]
        · rfl

private noncomputable def zModStdAddChar_12 (a : ℕ → ℤ) (M h : ℕ) [NeZero h] (x y : ZMod h) : ℍ → ℂ :=
  ∑ k : ZMod h, ((h : ℂ)⁻¹ * ZMod.stdAddChar (-(y * k))) •
    zModPeriodic a h x ∣[(2 : ℤ)] (matrixDetFinTwo (M / h) ^ k.val)

private lemma zModIdentity_272 (a : ℕ → ℤ) (M h : ℕ) [NeZero h] (x : ZMod h) :
    ∑ y : ZMod h, zModStdAddChar_12 a M h x y = zModPeriodic a h x := by
  have hc (k : ZMod h) := AddChar.sum_mulShift (-k) (ZMod.isPrimitive_stdAddChar h)
  simp only [zModStdAddChar_12, mul_neg, neg_eq_zero, ZMod.card] at hc ⊢
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul, ← Finset.mul_sum, hc]
  rw [Finset.sum_eq_single (0 : ZMod h) (fun k _ hk ↦ by simp [hk]) (by simp)]
  simp [Nat.cast_ne_zero.mpr (NeZero.ne h)]

private lemma powIdentity_905 {M h : ℕ} [NeZero h] {f : CuspForm (Gamma0 M) 2}
    {a : ℕ → ℤ} (hM : 1 ≤ M) (hh : h ^ 3 ∣ M) (hf : QExpansionCoeffCondition f a) (x : ZMod h) (j : ℕ) :
    zModPeriodic a h x ∣[(2 : ℤ)] (matrixDetFinTwo (M / h) ^ j) =
      zModPeriodic a h x ∣[(2 : ℤ)] (matrixDetFinTwo (M / h) ^ (j % h)) := by
  conv_lhs => rw [← Nat.div_add_mod j h, pow_add, pow_mul, SlashAction.slash_mul]
  congr 1
  induction j / h with
  | zero => simp
  | succ n ih => rw [pow_succ, SlashAction.slash_mul, ih, powIdentity_1101 hM hh hf]

private lemma zModIdentity_267 {M h : ℕ} [NeZero h] {f : CuspForm (Gamma0 M) 2}
    {a : ℕ → ℤ} (hM : 1 ≤ M) (hh : h ^ 3 ∣ M) (hf : QExpansionCoeffCondition f a) (x y : ZMod h) :
    zModStdAddChar_12 a M h x y ∣[(2 : ℤ)] matrixDetFinTwo (M / h) =
      ZMod.stdAddChar y • zModStdAddChar_12 a M h x y := by
  have hvalImpl (k : ZMod h) : (zModPeriodic a h x ∣[(2 : ℤ)] (matrixDetFinTwo (M / h) ^ k.val)) ∣[(2 : ℤ)]
      matrixDetFinTwo (M / h) = zModPeriodic a h x ∣[(2 : ℤ)] (matrixDetFinTwo (M / h) ^ (k + 1).val) := by
    rw [← SlashAction.slash_mul, ← pow_succ, powIdentity_905 hM hh hf x (k.val + 1),
      ← ZMod.val_natCast]
    push_cast
    rw [ZMod.natCast_zmod_val]
  simp only [zModStdAddChar_12, SlashAction.sum_slash, ModularForm.SL_smul_slash, hvalImpl, Finset.smul_sum,
    smul_smul]
  conv_lhs => rw [← (Equiv.subRight (1 : ZMod h)).sum_comp]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Equiv.subRight_apply, sub_add_cancel]
  rw [show -(y * (j - 1)) = y + -(y * j) by ring, AddChar.map_add_eq_mul, mul_left_comm]

private lemma isUnitZMod_2 {p α n : ℕ} (hp : p.Prime) (hn : ¬ p ∣ n) :
    IsUnit (n : ZMod (p ^ α)) :=
  (ZMod.isUnit_iff_coprime _ _).mpr
    (Nat.Coprime.pow_right α (Nat.coprime_comm.mp ((hp.coprime_iff_not_dvd).mpr hn)))

private lemma notIsUnitZMod {p α n : ℕ} (hp : p.Prime) (hα : 1 ≤ α) (hn : p ∣ n) :
    ¬ IsUnit (n : ZMod (p ^ α)) := fun hu ↦ by
  have hc : Nat.Coprime n p :=
    ((ZMod.isUnit_iff_coprime _ _).mp hu).coprime_dvd_right (dvd_pow_self p (by omega))
  exact hp.ne_one (Nat.eq_one_of_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd hn dvd_rfl))

private lemma powEqZero_46 {a : ℕ → ℤ} {p α : ℕ} (hp : p.Prime)
    (ha : ∀ n, a (p * n) = 0) {x : ZMod (p ^ α)} (hx : ¬ IsUnit x) :
    zModPeriodic a (p ^ α) x = 0 := by
  funext τ
  simp only [zModPeriodic, Pi.zero_apply]
  refine (tsum_congr fun n ↦ ?_).trans tsum_zero
  split_ifs with hn
  · obtain ⟨m, rfl⟩ : p ∣ n := not_not.mp fun hpn ↦ hx (hn ▸ isUnitZMod_2 hp hpn)
    simp [ha m]
  · rfl

private lemma zMod_249 {M h : ℕ} [NeZero h] {f : CuspForm (Gamma0 M) 2} {a : ℕ → ℤ}
    (hf : QExpansionCoeffCondition f a) : ∑ x : ZMod h, zModPeriodic a h x = (f : ℍ → ℂ) := by
  funext τ
  rw [Finset.sum_apply]
  refine (hasSum_sum fun x _ ↦ hasSumEqPeriodic_3 hf x τ).unique ?_
  have hc : ∀ n, (qExpansion 1 f).coeff n = a n := hf
  convert (subgroupStrictPeriods_2 f).hasSumQExpansion τ using 2 with n
  rw [← Finset.sum_mul, Finset.sum_ite_eq, hc]
  simp

private lemma powIdentity_718 {F : ℍ → ℂ} {γ : SL(2, ℤ)} {z : ℂ}
    (h : F ∣[(2 : ℤ)] γ = z • F) (n : ℕ) : F ∣[(2 : ℤ)] (γ ^ n) = z ^ n • F := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, SlashAction.slash_mul, ih, ModularForm.SL_smul_slash, h, smul_smul, pow_succ]

theorem hgoodDvdPowSelf : CorollariesCondition_481 := by
  intro hgood_4 hgood_8 hgood hsq hdvd hgood_10 hSLeSubmoduleCompletion W a M p α _ _ hE hL hp hα hh
  have hpq : p ∣ p ^ α := dvd_pow_self p (by omega)
  have hMStrictBound : p ^ α ∣ M := dvd_trans (dvd_pow_self _ three_ne_zero) hh
  have hPDvdM : p ∣ M := dvd_trans hpq hMStrictBound
  have hM : 1 ≤ M := hL.1
  obtain ⟨f, hf⟩ := hL.2.1
  have hap : ∀ n, a (p * n) = 0 := mulEqZero_59 hgood hsq hE hL hp
    (dvd_trans (pow_dvd_pow_of_dvd hpq 2) (dvd_trans (pow_dvd_pow _ (by norm_num)) hh))
  have hR := powDivisibility_31 hM hh hf
  have hR0Impl (x : ZMod (p ^ α)) : PeriodicOfComplexCondition (zModPeriodic a (p ^ α) x) := by simpa using hR x 0
  have hS (x y : ZMod (p ^ α)) : PeriodicOfComplexCondition (zModStdAddChar_12 a M (p ^ α) x y) :=
    PeriodicOfComplexCondition.mprInProof _ fun k _ ↦ (hR x k.val).smulZeroCastInjectiveEq _
  obtain ⟨hsupp, -⟩ := hgood_4 a M (p ^ α) hM hh ⟨f, hf⟩
  have hSneImpl (x y : ZMod (p ^ α)) (n : ℕ) (hn : (n : ZMod (p ^ α)) ≠ x) :
      (qExpansion 1 (zModStdAddChar_12 a M (p ^ α) x y)).coeff n = 0 := by
    rw [zModStdAddChar_12, PeriodicOfComplexCondition.qExpansionIdentity _ _ fun k _ ↦ hR x k.val]
    exact Finset.sum_eq_zero fun k _ ↦ by rw [hsupp x k.val n hn, mul_zero]
  have hT (t : ZMod (p ^ α)) (n : ℕ) : (qExpansion 1 (zModStdAddChar_8 a M (p ^ α) t)).coeff n =
      ∑ x : (ZMod (p ^ α))ˣ, (qExpansion 1 (zModStdAddChar_12 a M (p ^ α) x
        (t * ((x⁻¹ : (ZMod (p ^ α))ˣ) : ZMod _)))).coeff n := by
    have := PeriodicOfComplexCondition.qExpansionIdentity Finset.univ (fun _ ↦ (1 : ℂ)) (F := fun x : (ZMod (p ^ α))ˣ ↦
      zModStdAddChar_12 a M (p ^ α) x (t * ((x⁻¹ : (ZMod (p ^ α))ˣ) : ZMod _))) (fun x _ ↦ hS _ _) n
    simp only [one_smul, one_mul] at this
    rw [← this]
    simp only [zModStdAddChar_8, zModStdAddChar_12, mul_assoc]
  have hTuImpl (t : ZMod (p ^ α)) (n : ℕ) (hn : ¬ IsUnit (n : ZMod (p ^ α))) :
      (qExpansion 1 (zModStdAddChar_8 a M (p ^ α) t)).coeff n = 0 := by
    rw [hT]
    exact Finset.sum_eq_zero fun x _ ↦ hSneImpl _ _ n fun h ↦ hn (h ▸ x.isUnit)
  have hmul (t : ZMod (p ^ α)) (n : ℕ) : (qExpansion 1 (zModStdAddChar_8 a M (p ^ α) t)).coeff n =
      (qExpansion 1 (zModStdAddChar_8 a M (p ^ α) t)).coeff 1 * a n := by
    refine congrFun (bEqD (M := M) hp (fun l ↦ cardZMod W l)
      (b := fun n ↦ (qExpansion 1 (zModStdAddChar_8 a M (p ^ α) t)).coeff n)
      (d := fun n ↦ (qExpansion 1 (zModStdAddChar_8 a M (p ^ α) t)).coeff 1 * a n)
      (hTuImpl t 0 (notIsUnitZMod hp hα (dvd_zero p))) (by simp [hE.1])
      (fun n ↦ hTuImpl t _ (notIsUnitZMod hp hα (dvd_mul_right p n))) (fun n ↦ by simp [hap n])
      (fun l hl hlpImpl n ↦ hgood_8 a M (p ^ α) l (cardZMod W l) t hM hh ⟨f, hf⟩ hl
        (fun hd ↦ hlpImpl ((Nat.prime_dvd_prime_iff_eq hl hp).mp (hl.dvd_of_dvd_pow hd)))
        (mulEqCardZMod hgood hdvd hE hL l hl) n)
      (fun l hl _ n ↦ ?_) (by simp [hE.2.1])) n
    rw [mulEqCardZMod hgood hdvd hE hL l hl n]
    split_ifs <;> push_cast <;> ring
  set c : ZMod (p ^ α) → ℂ := fun t ↦ (qExpansion 1 (zModStdAddChar_8 a M (p ^ α) t)).coeff 1
  have hkeyImpl (x : (ZMod (p ^ α))ˣ) (y : ZMod (p ^ α)) :
      zModStdAddChar_12 a M (p ^ α) x y = c (y * x) • zModPeriodic a (p ^ α) x := by
    refine PeriodicOfComplexCondition.ext (hS _ _) ((hR0Impl _).smulZeroCastInjectiveEq _) fun n ↦ ?_
    rw [PeriodicOfComplexCondition.coeffIdentity_5 ((hR0Impl _).smulZeroCastInjectiveEq (c (y * x)))
      (c := fun n ↦ c (y * x) * ((if (n : ZMod (p ^ α)) = x then (a n : ℂ) else 0))) (fun τ ↦ by
        simpa [mul_assoc] using (hasSumEqPeriodic_3 hf (x : ZMod (p ^ α)) τ).mul_left (c (y * x)))]
    by_cases hn : (n : ZMod (p ^ α)) = x
    · have := hT (y * x) n
      rw [Finset.sum_eq_single x
        (fun z _ hzx ↦ hSneImpl _ _ n fun h ↦ hzx (Units.ext (h.symm.trans hn))) (by simp),
        Units.mul_inv_cancel_right] at this
      rw [← this, hmul, ite_eq_left_of_eq_true _ _ (eq_true hn)]
    · rw [hSneImpl _ _ n hn, ite_eq_right_of_eq_false _ _ (eq_false hn), mul_zero]
  have weierstrassPInProof_12 (x : (ZMod (p ^ α))ˣ) (t : ZMod (p ^ α)) (ht : c t ≠ 0) :
      zModPeriodic a (p ^ α) x ∣[(2 : ℤ)] matrixDetFinTwo (M / p ^ α) =
        ZMod.stdAddChar (t * ((x⁻¹ : (ZMod (p ^ α))ˣ) : ZMod _)) • zModPeriodic a (p ^ α) x := by
    have h1 := zModIdentity_267 hM hh hf (x : ZMod (p ^ α)) (t * ((x⁻¹ : (ZMod (p ^ α))ˣ) : ZMod _))
    rw [hkeyImpl x, Units.inv_mul_cancel_right, ModularForm.SL_smul_slash, smul_comm] at h1
    exact smul_right_injective _ ht h1
  have hR1 : zModPeriodic a (p ^ α) 1 ≠ 0 := fun h0 ↦ by
    have e1 := PeriodicOfComplexCondition.coeffIdentity_5 (hR0Impl 1) (fun τ ↦ hasSumEqPeriodic_3 hf 1 τ) 1
    rw [PeriodicOfComplexCondition.coeffIdentity_5 (hR0Impl 1) (c := fun _ ↦ 0) (fun τ ↦ by simp [h0, hasSum_zero]) 1] at e1
    simp [hE.2.1] at e1
  have hsum : ∑ y, c y = 1 := by
    have h1 := zModIdentity_272 a M (p ^ α) 1
    simp only [fun y ↦ (by simpa using hkeyImpl 1 y : zModStdAddChar_12 a M (p ^ α) 1 y =
      c y • zModPeriodic a (p    ^ α) 1), ← Finset.sum_smul] at h1
    have h3 : ((∑ y, c y) - 1) • zModPeriodic a (p ^ α) 1 = 0 := by
      rw [sub_smul, h1, one_smul, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp h3).resolve_right hR1)
  obtain ⟨t0, -, ht0Impl⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by rw [hsum]; exact one_ne_zero)
  by_cases hu : IsUnit t0
  · exact ⟨hu.unit, by simpa using weierstrassPInProof_12 1 t0 ht0Impl⟩
  exfalso
  obtain ⟨w, hw⟩ : p ∣ t0.val := not_not.mp fun hpn ↦
    hu (ZMod.natCast_zmod_val t0 ▸ isUnitZMod_2 hp hpn)
  have hz : ((p ^ α / p : ℕ) : ZMod (p ^ α)) * t0 = 0 := by
    rw [← ZMod.natCast_zmod_val t0, hw, ← Nat.cast_mul, ← mul_assoc,
      Nat.div_mul_cancel hpq, Nat.cast_mul, ZMod.natCast_self, zero_mul]
  have hfix (x : ZMod (p ^ α)) :
      zModPeriodic a (p ^ α) x ∣[(2 : ℤ)] (matrixDetFinTwo (M / p ^ α) ^ (p ^ α / p)) =
        zModPeriodic a (p ^ α) x := by
    by_cases hx : IsUnit x
    · obtain ⟨u, rfl⟩ := hx
      rw [powIdentity_718 (weierstrassPInProof_12 u t0 ht0Impl), ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul,
        ← mul_assoc, hz, zero_mul, AddChar.map_zero_eq_one, one_smul]
    · simp [powEqZero_46 hp hap hx]
  have hpowImpl : matrixDetFinTwo (M / p ^ α) ^ (p ^ α / p) = matrixDetFinTwo (M / p) := by
    rw [powEqMul_18]
    congr 1
    obtain ⟨m, hm⟩ := hMStrictBound
    obtain ⟨r, hr⟩ := hpq
    rw [hm, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero (NeZero.ne _)), hr,
      Nat.mul_div_cancel_left _ hp.pos, mul_assoc, Nat.mul_div_cancel_left _ hp.pos, mul_comm]
  have hfv : (f : ℍ → ℂ) ∣[(2 : ℤ)] matrixDetFinTwo (M / p) = f := by
    rw [← zMod_249 (h := p ^ α) hf, ← hpowImpl, SlashAction.sum_slash]
    exact Finset.sum_congr rfl fun x _ ↦ hfix x
  let S : Subgroup SL(2, ℤ) :=
    { carrier := {γ | (f : ℍ → ℂ) ∣[(2 : ℤ)] γ = f}
      mul_mem' := fun {x y} hx hy ↦ by
        simp only [Set.mem_ofPred_eq] at hx hy ⊢
        rw [SlashAction.slash_mul, hx, hy]
      one_mem' := SlashAction.slash_one _ _
      inv_mem' := fun {x} hx ↦ by
        simp only [Set.mem_ofPred_eq] at hx ⊢
        conv_lhs => rw [← hx]
        rw [← SlashAction.slash_mul, mul_inv_cancel, SlashAction.slash_one] }
  have hle : Gamma0 (M / p) ≤ S := by
    rw [← hSLeSubmoduleCompletion (M / p) p hp, Nat.mul_div_cancel' hPDvdM]
    refine sup_le (fun γ hγ ↦ ?_) (Subgroup.zpowers_le.mpr hfv)
    change (f : ℍ → ℂ) ∣[(2 : ℤ)] γ = f
    rw [ModularForm.SL_slash]
    exact SlashInvariantForm.slash_action_eqn f _ (Subgroup.mem_map_of_mem _ hγ)
  exact hL.2.2 p hp hPDvdM (hgood_10 M (M / p) f a hM (Nat.div_pos (Nat.le_of_dvd hM hPDvdM) hp.pos) hf
    fun γ hγ ↦ hle hγ)

end Corollaries
