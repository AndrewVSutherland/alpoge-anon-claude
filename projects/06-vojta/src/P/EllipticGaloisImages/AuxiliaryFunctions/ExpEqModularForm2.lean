module

public import P.EllipticGaloisImages.AuxiliaryFunctions.ExistsMatrixZModDet2
public import P.EllipticGaloisImages.AuxiliaryFunctions.AddSubgroupMatrixZMod
public import P.EllipticGaloisImages.AuxiliaryFunctions.ZModEqModularForm
public import P.EllipticGaloisImages.AuxiliaryFunctions.PowerSeriesEqMul

@[expose] public section

namespace LargeGaloisImage.E
open Corollaries hiding matrixZMod_3 DetModularGroupCondition finsuppSingle iccZMod_3 zModFinsuppSingle zModMatrixZMod iccZMod qParamIccZMod qParamIccZMod_2
  icc modularFormDiscriminant_3 iccZMod_2 iccZModIcc mvPowerSeriesSubring zModStdAddChar_2 mvPolynomialInProof_27 univFilter CoreMatrixZModSubringQParamData
open UpperHalfPlane Matrix Real Function.Periodic
open scoped MatrixGroups Manifold

variable {p : ℕ} [Fact p.Prime] {t : ℕ × ℕ} {N₀ m₀ : ℕ} {c : matrixZMod_3 p}
  {F : CardZModCondition p → matrixZMod_2 p → ℍ → ℂ} {ψ : CardZModCondition p}

theorem addSubgroupIdentity_7 (l : addSubgroupInProof p) (τ : ℍ) : matrixModularForm l τ = addSubgroupInProof_48 l τ / ModularForm.discriminant τ := by
  cases l <;> simp [matrixModularForm, modularFormDiscriminant_4, matrixInProof_165, addSubgroupInProof_48]

theorem matrixIdentity_1289 (l : addSubgroupInProof p) : corollariesInProof_8 (matrixInProof_165 l) = qParamInProof_2 l := by
  cases l <;> simp [corollariesInProof_8, matrixInProof_165, qParamInProof_2]

theorem valueNeZero_419 (l : addSubgroupInProof p) (τ : ℍ) : matrixModularForm l τ ≠ 0 :=
  addSubgroupIdentity_7 l τ ▸ div_ne_zero (addSubgroupNeZero_3 l τ) (ModularForm.discriminant_ne_zero τ)

theorem mDiff_19 (l : addSubgroupInProof p) : MDiff (matrixModularForm l) := by
  rw [funext (addSubgroupIdentity_7 l), UpperHalfPlane.mdifferentiable_iff]
  exact (UpperHalfPlane.mdifferentiable_iff.1 (mDiffAddSubgroup l)).div
    (UpperHalfPlane.mdifferentiable_iff.1 CuspForm.discriminant.holo') fun _ _ => ModularForm.discriminant_ne_zero _

theorem valueNeZero_314 (n : Option (ZMod p) → ℕ) (τ : ℍ) : zModMatrix_3 n τ ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun l _ => pow_ne_zero _ (valueNeZero_419 l τ)

theorem mDiff_8 (n : Option (ZMod p) → ℕ) : MDiff (zModMatrix_3 n) := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  exact DifferentiableOn.fun_finset_prod fun l _ => (UpperHalfPlane.mdifferentiable_iff.1 (mDiff_19 l)).pow _

theorem addEqMul_36 (n n' : Option (ZMod p) → ℕ) (τ : ℍ) : zModMatrix_3 (n + n') τ = zModMatrix_3 n τ * zModMatrix_3 n' τ := by
  simp [zModMatrix_3, pow_add, Finset.prod_mul_distrib]

theorem matrixIdentity_315 (n n' : Option (ZMod p) → ℕ) : matrixInProof_298 (n + n') = matrixInProof_298 n + matrixInProof_298 n' := by
  simp [matrixInProof_298, add_mul, Finset.sum_add_distrib]

theorem powEqProd_2 (n : addSubgroupInProof p → ℕ) (τ : ℍ) : (p : ℂ) ^ (12 * n none) * zModMatrix_3 n τ = ∏ l, addSubgroupModularForm l τ ^ n l := by
  simp only [zModMatrix_3, Fintype.prod_option, addSubgroupModularForm, addSubgroupIdentity_7, ↓reduceIte, reduceCtorEq, pow_zero, one_mul,
    mul_div_assoc, mul_pow, pow_mul, mul_assoc, one_pow]

theorem polynomialIdentityNeZero_2 (g : SL(2, ℤ)) : (polynomialIdentity p g.1).det ≠ 0 := by simp [H.polynomialIdentityEqDet]

theorem powIdentity_520 (g : SL(2, ℤ)) {n n' : addSubgroupInProof p → ℕ} (h : ∀ l, n' (addSubgroupInProof_39 (polynomialIdentity p g.1) l) = n l) (τ : ℍ) :
    (p : ℂ) ^ (12 * n' none) * zModMatrix_3 n' (g • τ) = (p : ℂ) ^ (12 * n none) * zModMatrix_3 n τ := by
  rw [powEqProd_2, powEqProd_2, ← (bijectiveAddSubgroup (polynomialIdentityNeZero_2 g)).prod_comp]
  simp only [h, addSubgroupIdentity_4]

theorem elimIdentity_110 (k : Fin 2) (u : Fin 2 → ZMod p) :
    elimInProof_7 k none u = if k = 0 then !![0, u 0; 0, u 1] else !![u 1, -u 0; 0, 0] := by
  unfold elimInProof_7
  split_ifs <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [matrixInProof_165, adjugate_fin_two, vecMulVec_apply, one_apply]

theorem elimEqMul_2 (k : Fin 2) (κ : ZMod p) (u : Fin 2 → ZMod p) :
    elimInProof_7 k (some κ) u = if k = 0 then !![u 0, u 0 * κ; u 1, u 1 * κ] else !![u 1 * κ, -(u 0 * κ); -u 1, u 0] := by
  unfold elimInProof_7
  split_ifs <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [matrixInProof_165, adjugate_fin_two, vecMulVec_apply]

theorem elimEqZero_8 (k : Fin 2) (l : addSubgroupInProof p) (u : Fin 2 → ZMod p) : (elimInProof_7 k l u).det = 0 := by
  cases l <;> simp only [elimIdentity_110, elimEqMul_2] <;> split_ifs <;> rw [det_fin_two_of] <;> ring

theorem elimNeZero_3 (k : Fin 2) (l : addSubgroupInProof p) {u : Fin 2 → ZMod p} (hu : u ≠ 0) : elimInProof_7 k l u ≠ 0 := by
  intro h
  refine hu ?_
  have a := congrFun (congrFun h 0) 0
  have b := congrFun (congrFun h 0) 1
  have c := congrFun (congrFun h 1) 0
  have d := congrFun (congrFun h 1) 1
  ext i
  cases l <;> simp only [elimIdentity_110, elimEqMul_2] at a b c d <;> split_ifs at a b c d <;> fin_cases i <;> simp_all

theorem elimIdentity_99 (k : Fin 2) (l : addSubgroupInProof p) (a : ZMod p) (u : Fin 2 → ZMod p) : elimInProof_7 k l (a • u) = a • elimInProof_7 k l u := by
  cases l <;> simp only [elimIdentity_110, elimEqMul_2] <;> split_ifs <;> simp [mul_assoc]

theorem elimIdentity_116 (l : addSubgroupInProof p) (u : Fin 2 → ZMod p) : (elimInProof_7 0 l u).adjugate = elimInProof_7 1 l u := rfl
theorem elimIdentity_112 (l : addSubgroupInProof p) (u : Fin 2 → ZMod p) : (elimInProof_7 1 l u).adjugate = elimInProof_7 0 l u := CardZModCondition.adjugateEqX _

theorem depInProof_36 (i y : ℕ) (U : Sub p) {a : ZMod p} (ha : a ≠ 0) (X : matrixZMod_2 p) (m : ℝ) :
    wt i y U (a • X) m = wt i y U X m := by
  have h : NegZeroBoxCondition U (a • X) ↔ NegZeroBoxCondition U X :=
    ⟨H.mulIdentityMulEqZeroIffLeft ha, fun h => H.mulIdentityMulEqZeroIffLeft (inv_ne_zero ha) (by rwa [smul_smul, inv_mul_cancel₀ ha, one_smul])⟩
  classical
  exact congrArg₂ (· + ·) (if_congr (U.smul_mem_iff ha) rfl rfl) (if_congr h rfl rfl)

theorem mulIdentity_1370 (i y : ℕ) (U : Sub p) {g h : matrixZMod_2 p} (hg : g.det ≠ 0) (hh : h.det ≠ 0) (X : matrixZMod_2 p) (m : ℝ) :
    wt i y (valuationStrictBound g h U) (g * X * h) m = wt i y U X m := by
  classical
  exact congrArg₂ (· + ·) (if_congr (H.iffSubmoduleMemMapEquiv hg hh) rfl rfl) (if_congr (H.mulIff_11 hg hh) rfl rfl)

theorem DetModularGroupCondition.smulZeroCastInjectiveEq (H : DetModularGroupCondition t N₀ m₀ c F) (hψ : ψ.subalgebraInProof t) {X : matrixZMod_2 p} (hX : X.det = 0)
    {a : ZMod p} (ha : a ≠ 0) : c ψ 0 (a • X) = c ψ 0 X := by
  by_cases h0 : X = 0
  · rw [h0, smul_zero]
  have h := (H.2.2 ψ hψ).2.2.2.2.2.1
  exact Int.cast_injective (α := ℝ) 
    (by rw [h _ (by simp [hX]) (smul_ne_zero ha h0), h _ hX h0]; exact congrArg _ (depInProof_36 _ _ ψ ha X 0))

theorem DetModularGroupCondition.elimIdentity_15 (H : DetModularGroupCondition t N₀ m₀ c F) (hψ : ψ.subalgebraInProof t) (k : Fin 2) (l : addSubgroupInProof p) :
    (coeffEqSupport k c ψ l : ℤ) = c ψ 0 (elimInProof_7 k l ![1, 0]) := by
  refine Int.toNat_of_nonneg (Int.cast_nonneg_iff (R := ℝ).1 ?_)
  rw [(H.2.2 ψ hψ).2.2.2.2.2.1 _ (elimEqZero_8 _ _ _) (elimNeZero_3 _ _ (by simp))]
  exact mul_nonneg (Nat.cast_nonneg _) (valueNonneg_26 _ _ _ _ _)

theorem DetModularGroupCondition.elimIdentity_93 (H : DetModularGroupCondition t N₀ m₀ c F) (hψ : ψ.subalgebraInProof t) (k : Fin 2) (l : addSubgroupInProof p) :
    (coeffEqSupport k c ψ l : ℝ) = N₀ * wt t.1 t.2 ψ (elimInProof_7 k l ![1, 0]) 0 := by
  rw [← (H.2.2 ψ hψ).2.2.2.2.2.1 _ (elimEqZero_8 _ _ _) (elimNeZero_3 _ _ (by simp)), ← H.elimIdentity_15 hψ, Int.cast_natCast]

theorem notInPrimeIff_2 (U : Sub p) {g h : matrixZMod_2 p} (hg : g.det ≠ 0) (hh : h.det ≠ 0) (X : matrixZMod_2 p) :
    CardZModCondition.notInPrime (valuationStrictBound g h U) (g * X * h) ↔ CardZModCondition.notInPrime U X := by
  have e : Module.finrank (ZMod p) (valuationStrictBound g h U) = Module.finrank (ZMod p) U :=
    (Submodule.equivMapOfInjective _ (LinearMap.injective_iff_surjective.2 fun A => ⟨_, H.mulEqA_3 hg hh A⟩)
      U).finrank_eq.symm
  simp only [CardZModCondition.notInPrime, H.iffSubmoduleMemMapEquiv hg hh, H.mulIff_11 hg hh, e]

theorem unfoldIfCongrEq {k : Fin 2} {l l' : addSubgroupInProof p} {g h A : matrixZMod_2 p} (hg : g.det ≠ 0) (hh : h.det ≠ 0) (hA : A.det ≠ 0)
    (e : ∀ u, g * elimInProof_7 k l u * h = elimInProof_7 k l' (A *ᵥ u)) (ψ : CardZModCondition p) : ext k (valuationStrictBound g h ψ) N₀ l' = ext k ψ N₀ l := by
  classical
  unfold ext
  refine if_congr ⟨fun ⟨u, a, b⟩ => ?_, fun ⟨u, a, b⟩ =>
    ⟨A *ᵥ u, fun z => a (eq_zero_of_mulVec_eq_zero hA z), e u ▸ (notInPrimeIff_2 ψ hg hh _).2 b⟩⟩ rfl rfl
  have r : A *ᵥ (A⁻¹ *ᵥ u) = u := by rw [mulVec_mulVec, mul_nonsing_inv _ hA.isUnit, one_mulVec]
  exact ⟨A⁻¹ *ᵥ u, fun z => a (by rw [← r, z, mulVec_zero]), (notInPrimeIff_2 ψ hg hh _).1 (by rwa [e, r])⟩

theorem DetModularGroupCondition.detFinTwoFinCasesEq (H : DetModularGroupCondition t N₀ m₀ c F) (hψ : ψ.subalgebraInProof t) {k : Fin 2} {l l' : addSubgroupInProof p} {g h A : matrixZMod_2 p}
    (hg : g.det ≠ 0) (hh : h.det ≠ 0) (hA : A.det ≠ 0) (h0 : A 1 0 = 0)
    (e : ∀ u, g * elimInProof_7 k l u * h = elimInProof_7 k l' (A *ᵥ u)) : coeffEqSupport k c (valuationStrictBound g h ψ) l' = coeffEqSupport k c ψ l := by
  have a : A 0 0 ≠ 0 := fun z => hA (by simp [det_fin_two, z, h0])
  have r : A *ᵥ ![1, 0] = A 0 0 • ![1, 0] := by
    ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two, h0]
  refine Nat.cast_injective (R := ℝ) ?_
  rw [H.elimIdentity_93 (ψ := valuationStrictBound g h ψ) (LargeGaloisImage.H.submoduleEquivMapOfInjective hg hh hψ), H.elimIdentity_93 hψ]
  exact congrArg _ ((depInProof_36 _ _ _ a _ 0).symm.trans (by rw [← elimIdentity_99, ← r, ← e]; exact mulIdentity_1370 _ _ ψ hg hh _ 0))

theorem aNeElim {g : matrixZMod_2 p} (hg : g.det ≠ 0) (l : addSubgroupInProof p) : ∃ a : ZMod p, a ≠ 0 ∧
    ∀ u, g * elimInProof_7 1 l u * 1 = elimInProof_7 1 (addSubgroupInProof_39 g l) ((a • (1 : matrixZMod_2 p)) *ᵥ u) := by
  have k : ∀ l : addSubgroupInProof p, ∃ ε : ZMod p, ε * ε = 1 ∧ ∀ u, elimInProof_7 1 l u = ε • vecMulVec (addSubgroupZMod l) ![-u 1, u 0] := fun l => by
    cases l
    · exact ⟨-1, by simp, fun u => by
        ext i j; fin_cases i <;> fin_cases j <;> simp [elimIdentity_110, addSubgroupZMod, vecMulVec_apply]⟩
    · exact ⟨1, by simp, fun u => by
        ext i j; fin_cases i <;> fin_cases j <;> simp [elimEqMul_2, addSubgroupZMod, vecMulVec_apply, mul_comm]⟩
  obtain ⟨a, ha, e⟩ := kNeAddSubgroup hg l
  obtain ⟨ε, h1, e1⟩ := k l
  obtain ⟨ε', h2, e2⟩ := k (addSubgroupInProof_39 g l)
  refine ⟨ε * a * ε', mul_ne_zero (mul_ne_zero (left_ne_zero_of_mul_eq_one h1) ha) (left_ne_zero_of_mul_eq_one h2),
    fun u => ?_⟩
  rw [smul_mulVec, one_mulVec, elimIdentity_99, e1, e2, mul_one, Matrix.mul_smul, mul_vecMulVec, e, smul_vecMulVec, smul_smul,
    smul_smul, mul_assoc _ ε', h2, mul_one]

theorem detNeElim {s : ZMod p} (hs : s ≠ 0) (k : Fin 2) (l : addSubgroupInProof p) : ∃ A : matrixZMod_2 p, A.det ≠ 0 ∧ A 1 0 = 0 ∧
    ∀ u, !![1, 0; 0, s⁻¹] * elimInProof_7 k l u * !![1, 0; 0, s] = elimInProof_7 k (l.map (· * s)) (A *ᵥ u) := by
  cases l
  · refine ⟨!![s, 0; 0, 1], by simpa using hs, rfl, fun u => ?_⟩
    simp only [Option.map, elimIdentity_110]
    split_ifs <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [vecHead, vecTail] <;> field_simp
  · refine ⟨!![1, 0; 0, s⁻¹], by simpa using hs, rfl, fun u => ?_⟩
    simp only [Option.map, elimEqMul_2]
    split_ifs <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [vecHead, vecTail] <;> field_simp

theorem fEqG_2 {g : matrixZMod_2 p} (hg : g.det ≠ 0) : ext 0 (g * ψ) N₀ = ext 0 ψ N₀ :=
  funext fun l => unfoldIfCongrEq hg (by simp) hg (fun u => (mul_one _).trans (mul_vecMulVec _ _ _)) ψ

theorem addSubgroupIdentity_11 {g : matrixZMod_2 p} (hg : g.det ≠ 0) (ψ : CardZModCondition p) (l : addSubgroupInProof p) :
    ext 1 (g * ψ) N₀ (addSubgroupInProof_39 g l) = ext 1 ψ N₀ l := by
  obtain ⟨a, ha, e⟩ := aNeElim hg l
  exact unfoldIfCongrEq hg (by simp) (by simpa using ha) e ψ

theorem DetModularGroupCondition.addSubgroupIdentity_6 (H : DetModularGroupCondition t N₀ m₀ c F) (hψ : ψ.subalgebraInProof t) {g : matrixZMod_2 p} (hg : g.det ≠ 0) (l : addSubgroupInProof p) :
    coeffEqSupport 1 c (g * ψ) (addSubgroupInProof_39 g l) = coeffEqSupport 1 c ψ l := by
  obtain ⟨a, ha, e⟩ := aNeElim hg l
  exact H.detFinTwoFinCasesEq hψ hg (by simp) (by simpa using ha) (by simp) e

theorem mulIdentity_786 {s : ZMod p} (hs : s ≠ 0) (k l) :
    ext k (!![1, 0; 0, s⁻¹] * ψ * !![1, 0; 0, s]) N₀ (Option.map (· * s) l) = ext k ψ N₀ l := by
  obtain ⟨A, a, -, e⟩ := detNeElim hs k l
  rw [CardZModCondition.sumIdentity_32]
  exact unfoldIfCongrEq (by simpa using hs) (by simpa using hs) a e ψ

theorem DetModularGroupCondition.mulIdentity_838 (H : DetModularGroupCondition t N₀ m₀ c F) (hψ : ψ.subalgebraInProof t) {s : ZMod p} (hs : s ≠ 0) (k l) :
    coeffEqSupport k c (!![1, 0; 0, s⁻¹] * ψ * !![1, 0; 0, s]) (Option.map (· * s) l) = coeffEqSupport k c ψ l := by
  obtain ⟨A, a, b, e⟩ := detNeElim hs k l
  rw [CardZModCondition.sumIdentity_32]
  exact H.detFinTwoFinCasesEq hψ (by simpa using hs) (by simpa using hs) a b e

theorem bijectiveAddSubgroup_2 {s : ZMod p} (hs : s ≠ 0) : Function.Bijective (Option.map (· * s) : addSubgroupInProof p → addSubgroupInProof p) :=
  (Equiv.mulRight₀ s hs).optionCongr.bijective

theorem matrixIdentity_744 {s : ZMod p} (hs : s ≠ 0) {n n' : Option (ZMod p) → ℕ} (h : ∀ l, n' (l.map (· * s)) = n l) :
    matrixInProof_298 n' = matrixInProof_298 n := by
  rw [matrixInProof_298, ← (bijectiveAddSubgroup_2 hs).sum_comp]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [h]
  cases l <;> simp [matrixIdentity_1289, qParamInProof_2]

theorem notInPrimeIff (ψ : CardZModCondition p) (X : matrixZMod_2 p) : CardZModCondition.notInPrime ψ.adjugateFactorial X.adjugate ↔ CardZModCondition.notInPrime ψ X :=
  or_congr (CardZModCondition.submoduleIff_42 ψ X) (and_congr (Eq.congr_left (CardZModCondition.finrankIdentity_66 ψ)) (CardZModCondition.adjoinIffMvPolynomial ψ X))

theorem adjugateFactorialIdentity : ext 0 ψ.adjugateFactorial N₀ = ext 1 ψ N₀ ∧ ext 1 ψ.adjugateFactorial N₀ = ext 0 ψ N₀ := by
  classical
  exact ⟨funext fun l => if_congr (exists_congr fun u => and_congr_right' (elimIdentity_112 l u ▸ notInPrimeIff ψ _)) rfl rfl,
    funext fun l => if_congr (exists_congr fun u => and_congr_right' (notInPrimeIff ψ _)) rfl rfl⟩

theorem DetModularGroupCondition.adjugateFactorialIdentity_2 (H : DetModularGroupCondition t N₀ m₀ c F) (hψ : ψ.subalgebraInProof t) :
    coeffEqSupport 0 c ψ.adjugateFactorial = coeffEqSupport 1 c ψ ∧ coeffEqSupport 1 c ψ.adjugateFactorial = coeffEqSupport 0 c ψ ∧ coeffEqSupport 1 c ψ none = coeffEqSupport 0 c ψ none := by
  refine ⟨funext fun l => ?_, funext fun l => ?_, ?_⟩
  · rw [coeffEqSupport, ← elimIdentity_112, (H.2.2 ψ hψ).2.2.2.2.2.2.2.2.1, coeffEqSupport]
  · rw [coeffEqSupport, ← elimIdentity_116, (H.2.2 ψ hψ).2.2.2.2.2.2.2.2.1, coeffEqSupport]
  · rw [coeffEqSupport, coeffEqSupport, ← H.smulZeroCastInjectiveEq hψ (elimEqZero_8 _ _ _) (neg_ne_zero.2 one_ne_zero)]
    simp [elimIdentity_110]

theorem DetModularGroupCondition.zModEqPow_3 (H : DetModularGroupCondition t N₀ m₀ c F) (hψ : ψ.subalgebraInProof t) (g : SL(2, ℤ)) (τ : ℍ) :
    (p : ℂ) ^ (12 * coeffEqSupport 0 c (g.1.map ((↑) : ℤ → ZMod p) * ψ) none) *
      qParamInProof 1 c (g.1.map ((↑) : ℤ → ZMod p) * ψ) N₀ (g • τ) =
    (p : ℂ) ^ (12 * coeffEqSupport 0 c ψ none) * qParamInProof 1 c ψ N₀ τ := by
  rw [← (H.adjugateFactorialIdentity_2 hψ).2.2, ← (H.adjugateFactorialIdentity_2 (hψ.left (polynomialIdentityNeZero_2 g))).2.2, qParamInProof, qParamInProof, ← mul_assoc, ← mul_assoc,
    ← pow_add, ← pow_add, ← mul_add, ← mul_add]
  exact powIdentity_520 g (n := coeffEqSupport 1 c ψ + ext 1 ψ N₀) (n' := coeffEqSupport 1 c (polynomialIdentity p g.1 * ψ) + ext 1 (polynomialIdentity p g.1 * ψ) N₀) (fun l => by
    rw [Pi.add_apply, Pi.add_apply, H.addSubgroupIdentity_6 hψ (polynomialIdentityNeZero_2 g), addSubgroupIdentity_11 (polynomialIdentityNeZero_2 g)]) τ

theorem matrixEqProd_9 {T : ℂ} (hT : T ≠ 0) (n : addSubgroupInProof p → ℕ) :
    T ^ (-matrixInProof_298 n) = ∏ l, (T ^ ((p : ℤ) - qParamInProof_2 l)) ^ n l := by
  have k : ∀ s : Finset (addSubgroupInProof p), T ^ (-∑ l ∈ s, n l * ((corollariesInProof_8 (matrixInProof_165 l) : ℤ) - p)) =
      ∏ l ∈ s, (T ^ ((p : ℤ) - qParamInProof_2 l)) ^ n l := fun s => by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.prod_insert hi, neg_add, zpow_add₀ hT, ih, ← zpow_natCast, ← _root_.zpow_mul,
        matrixIdentity_1289]
      congr 2
      ring
  exact k _

theorem qParamIdentity_8 (n : addSubgroupInProof p → ℕ) (τ : ℍ) : qParam p τ ^ (-matrixInProof_298 n) * zModMatrix_3 n τ =
    ∏ l, (qParam p τ ^ ((p : ℤ) - qParamInProof_2 l) * addSubgroupInProof_48 l τ / ModularForm.discriminant τ) ^ n l := by
  rw [matrixEqProd_9 (qParam_ne_zero _), zModMatrix_3, ← Finset.prod_mul_distrib]
  simp only [addSubgroupIdentity_7, mul_div_assoc, mul_pow]

theorem hasSumGtPowerSeries_2 {ι : Type} (s : Finset ι) {V : ι → PowerSeries (subringInProof_6 p)} {T : ℂ} {v : ι → ℂ}
    (h : ∀ i, HasSum (fun j => ((PowerSeries.coeff j (V i) : subringInProof_6 p) : ℂ) * T ^ j) (v i)) :
    HasSum (fun j => ((PowerSeries.coeff j (∏ i ∈ s, V i) : subringInProof_6 p) : ℂ) * T ^ j) (∏ i ∈ s, v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasSum_single (f := fun j => ((PowerSeries.coeff j (1 : PowerSeries (subringInProof_6 p)) :
      subringInProof_6 p) : ℂ) * T ^ j) 0 fun j hj => by simp [PowerSeries.coeff_one, hj]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    have a := (h i).summable.norm
    have b := ih.summable.norm
    have k := (summable_norm_sum_mul_antidiagonal_of_summable_norm a b).of_norm.hasSum
    rw [← tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm a b, (h i).tsum_eq, ih.tsum_eq] at k
    convert k using 2 with j
    rw [PowerSeries.coeff_mul, AddSubmonoidClass.coe_finset_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hx, MulMemClass.coe_mul]
    ring

theorem powerSeriesIdentity_15 : ∃ V : (Option (ZMod p) → ℕ) → PowerSeries (subringInProof_6 p),
    (∀ n, IsUnit (PowerSeries.constantCoeff (V n)) ∧ ∀ τ : ℍ, HasSum (fun j =>
      ((PowerSeries.coeff j (V n) : subringInProof_6 p) : ℂ) * qParam p τ ^ j) (qParam p τ ^ (-matrixInProof_298 n) * zModMatrix_3 n τ)) ∧
    ∀ (σ : subringInProof_6 p ≃+* subringInProof_6 p) (s : ZMod p), s ≠ 0 → σ (subringInProof_48 p) = subringInProof_48 p ^ s.val →
      ∀ n n', (∀ l, n' (l.map (· * s)) = n l) → PowerSeries.map σ.toRingHom (V n) = V n' := by
  obtain ⟨V, h1, h2⟩ := powerSeriesEqMul_3 (p := p)
  refine ⟨fun n => ∏ l, V l ^ n l, fun n => ⟨?_, fun τ => ?_⟩, fun σ s hs hσ n n' h => ?_⟩
  · rw [map_prod]
    exact IsUnit.prod_univ_iff.2 fun l => by rw [map_pow]; exact (h1 l).1.pow _
  · rw [qParamIdentity_8]
    exact hasSumGtPowerSeries_2 _ fun l => by
      simpa only [Finset.prod_const, Finset.card_range] using hasSumGtPowerSeries_2 (Finset.range (n l)) fun _ => (h1 l).2 τ
  · simp only
    rw [map_prod, ← (bijectiveAddSubgroup_2 hs).prod_comp fun l => V l ^ n' l]
    simp only [map_pow, h2 σ s hs hσ, h, mul_comm s]

theorem DetModularGroupCondition.expEqModularForm (H : DetModularGroupCondition t N₀ m₀ c F) (hψ : ψ.subalgebraInProof t) (τ : ℍ) :
    Complex.exp (24 * zModMatrixZMod 0 c ψ τ) * qParam p τ ^ matrixInProof_298 (coeffEqSupport 0 c ψ) =
      zModMatrix_3 (coeffEqSupport 0 c ψ) τ * (ModularForm.discriminant τ / qParam p τ ^ p) ^ c ψ 0 0 := by
  have hT : qParam p (τ : ℂ) ≠ 0 := qParam_ne_zero _
  have hΔ := ModularForm.discriminant_ne_zero τ
  have hE := div_ne_zero hΔ (pow_ne_zero p hT)
  rw [← eq_mul_inv_iff_mul_eq₀ (zpow_ne_zero _ hT), ← _root_.zpow_neg, mul_comm _ (_ ^ (-_)), ← mul_assoc,
    zModMatrixZMod, expEqAddSubgroup _ (fun l => coeffEqSupport 0 c ψ l) (c ψ 0 0)
    (fun l => H.elimIdentity_15 hψ 0 l ▸ (dvd_mul_left _ _).trans ((H.2.2 ψ hψ).2.2.1 _ _)) fun x => ?_,
    qParamIdentity_8, zpow_sub₀ hE, ← Nat.cast_sum, zpow_natCast, ← Finset.prod_pow_eq_pow_sum, mul_div_assoc',
    mul_div_right_comm, ← Finset.prod_div_distrib]
  · congr 1
    refine Finset.prod_congr rfl fun l _ => ?_
    rw [zpow_natCast, ← div_pow, zpow_sub₀ hT, zpow_natCast, zpow_natCast]
    congr 1
    field_simp
  · simp only [H.elimIdentity_15 hψ, ↓reduceIte, matrixZMod_4]
    push_cast
    generalize (x.1 : ZMod p) + 1 = a
    generalize x.2 = b
    by_cases ha : a = 0
    · by_cases hb : b = 0
      · rw [if_pos ⟨ha, hb⟩, ha, hb]
        congr 1
        ext i j
        fin_cases i <;> fin_cases j <;> rfl
      · rw [if_neg (fun h => hb h.2), ← H.smulZeroCastInjectiveEq hψ (elimEqZero_8 _ _ _) hb]
        simp [ha, uniformCondition, elimIdentity_110]
    · rw [if_neg (fun h => ha h.1), ← H.smulZeroCastInjectiveEq hψ (elimEqZero_8 _ _ _) ha]
      simp [ha, uniformCondition, elimEqMul_2, mul_div_cancel₀]

end LargeGaloisImage.E
