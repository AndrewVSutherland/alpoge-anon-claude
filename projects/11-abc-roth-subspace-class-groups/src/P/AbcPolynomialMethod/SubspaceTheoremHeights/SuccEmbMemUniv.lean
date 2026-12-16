import P.AbcPolynomialMethod.SubspaceTheoremHeights.MatrixIdentity
import P.AbcPolynomialMethod.SubspaceTheoremHeights.ComputableConditionCondition
section

noncomputable section
namespace ExplicitBounds.SubspaceTheorem
open Arithmetic Arithmetic.Roth Arithmetic.Roth.Subspace
open Matrix Finset

theorem dimEqDet_3 {R : Type} [CommRing R] {n s : ℕ} (v u : Fin s → Fin n → R) :
    dimInProof_4 v ⬝ᵥ dimInProof_4 u = (of fun a b => v a ⬝ᵥ u b).det := by
  have h : (of fun a b => v a ⬝ᵥ u b : Matrix (Fin s) (Fin s) R) =
      (of fun a i => v a i : Matrix (Fin s) (Fin n) R) * (of fun i b => u b i) := by
    ext a b
    simp [mul_apply, dotProduct]
  rw [h, detEqSubmatrix, dotProduct]
  refine Finset.sum_congr rfl fun I _ => ?_
  congr 1
  rw [← det_transpose]
  rfl

theorem linearMapPiApplyEqSumUnivGt {K : Type} [Field K] {n : ℕ} (f : (Fin n → K) →ₗ[K] K)
    (z : Fin n → K) : f z = (fun i => f fun j => if i = j then 1 else 0) ⬝ᵥ z := by
  rw [LinearMap.pi_apply_eq_sum_univ f z, dotProduct]
  exact Finset.sum_congr rfl fun i _ => by rw [smul_eq_mul, mul_comm]

theorem valueNeZero_293 {K : Type} [Field K] {n : ℕ} {T : Submodule K (Fin n → K)}
    {z : Fin n → K} (hz : z ∉ T) : ∃ y : Fin n → K, (∀ w ∈ T, y ⬝ᵥ w = 0) ∧ y ⬝ᵥ z ≠ 0 := by
  obtain ⟨f, hfz, hf⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hz inferInstance
  refine ⟨fun i => f fun j => if i = j then 1 else 0, fun w hw => ?_, ?_⟩
  · rw [← linearMapPiApplyEqSumUnivGt]
    have hmapImpl : f w ∈ T.map f := Submodule.mem_map_of_mem hw
    rwa [hf, Submodule.mem_bot] at hmapImpl
  · rwa [← linearMapPiApplyEqSumUnivGt]

theorem existsMulVecLinSingle {K : Type} [Field K] {n k : ℕ} {u : Fin k → Fin n → K}
    (hu : LinearIndependent K u) :
    ∃ F : Fin k → Fin n → K, ∀ a b, F a ⬝ᵥ u b = if a = b then 1 else 0 := by
  classical
  let φ : (Fin k → K) →ₗ[K] (Fin n → K) := (of fun i b => u b i).mulVecLin
  have hφ : ∀ b, φ (Pi.single b 1) = u b := by
    intro b
    ext i
    simp [φ, mulVec, dotProduct, Pi.single_apply]
  have hkerImpl : LinearMap.ker φ = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro g hg
    have h0 : ∑ b, g b • u b = 0 := by
      ext i
      have hi := congrFun hg i
      simp only [φ, mulVecLin_apply, mulVec, dotProduct, of_apply, Pi.zero_apply] at hi
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      rw [← hi]
      exact Finset.sum_congr rfl fun b _ => mul_comm _ _
    funext b
    exact Fintype.linearIndependent_iff.mp hu g h0 b
  obtain ⟨ψ, hψ⟩ := φ.exists_leftInverse_of_injective hkerImpl
  refine ⟨fun a i => ψ (fun j => if i = j then 1 else 0) a, fun a b => ?_⟩
  have h1 : ψ (u b) = Pi.single b 1 := by
    rw [← hφ b, ← LinearMap.comp_apply, hψ, LinearMap.id_apply]
  have h2 := linearMapPiApplyEqSumUnivGt ((LinearMap.proj a).comp ψ) (u b)
  simp only [LinearMap.comp_apply, LinearMap.proj_apply] at h2
  rw [← h2, h1, Pi.single_apply]

theorem consInProof_16 {K : Type} [Field K] {n : ℕ} (y : Fin n → K) (c : K)
    (z : Fin n → K) (hz : y ⬝ᵥ z = 0) (r : Fin (n + 1)) :
    succInProof n r ⬝ᵥ (fun i => (c + y i) * z i) =
      (Fin.cons c (fun i => c + y i) : Fin (n + 1) → K) r * (succInProof n r ⬝ᵥ z) := by
  cases r using Fin.cases with
  | zero =>
    have hz' : ∑ i, y i * z i = 0 := hz
    simp only [succInProof, dotProduct, true_or, ite_true, one_mul, Fin.cons_zero, add_mul,
      Finset.sum_add_distrib, Finset.mul_sum, hz', add_zero]
  | succ i =>
    simp [succInProof, dotProduct, Fin.succ_ne_zero, Fin.succ_inj]

theorem hTtopFinrank {K : Type} [Field K] [NumberField K] {n : ℕ}
    {T : Submodule K (Fin n → K)} (hT : ProjectiveVarietiesGeneralTypeCase (succInProof (K := K) n) T) :
    ∃ I : Finset (Fin n), I.Nonempty ∧ ∀ z ∈ T, ∑ i ∈ I, z i = 0 := by
  classical
  obtain ⟨_, hTtop, dualNumber_35⟩ := hT
  set u := finrankInProof_2 T
  have hSpaceMemSubmodule : ∀ b, u b ∈ T := fun b => (Module.finBasisOfFinrankEq K T rfl b).2
  have hspanImpl : Submodule.span K (Set.range u) = T := by
    have hr : Set.range u = T.subtype '' Set.range (Module.finBasisOfFinrankEq K T rfl) := by
      rw [← Set.range_comp]
      rfl
    rw [hr, Submodule.span_image, Module.Basis.span_eq, Submodule.map_subtype_top]
  obtain ⟨z, -, hz⟩ := SetLike.exists_of_lt (lt_top_iff_ne_top.mpr hTtop)
  obtain ⟨y, hyT, hyz⟩ := valueNeZero_293 hz
  obtain ⟨i₀, hi₀⟩ : ∃ i₀, y i₀ ≠ 0 :=
    Function.ne_iff.mp fun h => hyz (by simp [h, dotProduct])
  obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset (Finset.univ.image fun i => -y i)
  set t : Fin n → K := fun i => c + y i
  have ht : ∀ i, t i ≠ 0 := by
    intro i h
    have h' : c + y i = 0 := h
    exact hc (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, by linear_combination -h'⟩)
  set u' : Fin (Module.finrank K T) → Fin n → K := fun b i => t i * u b i with hu'
  have hmem : dimInProof_4 u' ∈ submoduleInProof_107 (succInProof (K := K) n) (dimInProof_4 u) := by
    intro J hJImpl
    rw [dimInProof_6, dimEqDet_3] at hJImpl ⊢
    have heq : (of fun a b => succInProof n (J a) ⬝ᵥ u' b) =
        of fun a b => (Fin.cons c t : Fin (n + 1) → K) (J a) * (succInProof n (J a) ⬝ᵥ u b) := by
      ext a b
      exact consInProof_16 y c (u b) (hyT _ (hSpaceMemSubmodule b)) (J a)
    have hcol := det_mul_column (fun a => (Fin.cons c t : Fin (n + 1) → K) (J a))
      (of fun a b => succInProof (K := K) n (J a) ⬝ᵥ u b)
    simp only [of_apply] at hcol
    rw [heq, hcol, hJImpl, mul_zero]
  rw [dualNumber_35, Submodule.mem_span_singleton] at hmem
  obtain ⟨γ, hγ⟩ := hmem
  have hLinearIndependentEqBy_11 : LinearIndependent K u' := by
    have hLinearIndependentIdentity_8 : LinearIndependent K u :=
      (Module.finBasisOfFinrankEq K T rfl).linearIndependent.map' T.subtype T.ker_subtype
    rw [Fintype.linearIndependent_iff] at hLinearIndependentIdentity_8 ⊢
    intro g hg
    apply hLinearIndependentIdentity_8 g
    ext i
    have hi := congrFun hg i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, hu'] at hi ⊢
    have hi' : t i * ∑ b, g b * u b i = 0 := by
      rw [Finset.mul_sum, ← hi]
      exact Finset.sum_congr rfl fun b _ => by ring
    exact (mul_eq_zero.mp hi').resolve_left (ht i)
  obtain ⟨F, hF⟩ := existsMulVecLinSingle hLinearIndependentEqBy_11
  have hinv : ∀ b, u' b ∈ T := by
    intro b
    by_contra hb
    obtain ⟨y', hMeasurableConditionIdentity_6, hHyIdentity_3⟩ := valueNeZero_293 hb
    set v := Function.update F b y' with hvImpl
    have h1 : dimInProof_4 v ⬝ᵥ dimInProof_4 u' = y' ⬝ᵥ u' b := by
      rw [dimEqDet_3]
      have hmat : (of fun a d => v a ⬝ᵥ u' d) = updateRow 1 b (fun d => y' ⬝ᵥ u' d) := by
        ext a d
        by_cases h : a = b
        · subst h
          simp [hvImpl]
        · simp [hvImpl, h, hF, one_apply]
      rw [hmat, ← transpose_one, updateRow_transpose, det_transpose, ← cramer_apply, cramer_one,
        Module.End.one_apply]
    have h2 : dimInProof_4 v ⬝ᵥ dimInProof_4 u' = 0 := by
      rw [← hγ, dotProduct_smul, dimEqDet_3, smul_eq_mul,
        det_eq_zero_of_row_eq_zero b (fun d => by simp [hvImpl, hMeasurableConditionIdentity_6 _ (hSpaceMemSubmodule d)]), mul_zero]
    exact hHyIdentity_3 (h1.symm.trans h2)
  have powLePowIffRightOfLtOne : ∀ w ∈ T, (fun i => t i * w i) ∈ T := by
    intro w hw
    rw [← hspanImpl] at hw
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨b, rfl⟩ := hw
      exact hinv b
    | zero =>
      convert T.zero_mem using 1
      ext i
      simp
    | add w₁ w₂ _ _ h₁ h₂ =>
      convert T.add_mem h₁ h₂ using 1
      ext i
      simp [mul_add]
    | smul a w _ h =>
      convert T.smul_mem a h using 1
      ext i
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
  have hprodImpl : ∀ S : Finset K, ∀ w ∈ T, (fun i => (∏ s ∈ S, (t i - s)) * w i) ∈ T := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro w hw
      simpa using hw
    | insert s S hs ih =>
      intro w hw
      have h1 := ih w hw
      convert T.sub_mem (powLePowIffRightOfLtOne _ h1) (T.smul_mem s h1) using 1
      ext i
      simp only [Finset.prod_insert hs, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
  set S := (Finset.univ.image t).erase (t i₀)
  set P₀ := ∏ s ∈ S, (t i₀ - s)
  have hMvPolynomialOptionEquivPolynomial : P₀ ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun s hs => sub_ne_zero.mpr (Finset.ne_of_mem_erase hs).symm
  have hP : ∀ i, ∏ s ∈ S, (t i - s) = if t i = t i₀ then P₀ else 0 := by
    intro i
    split_ifs with h
    · rw [h]
    · exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨h, Finset.mem_image_of_mem t
        (Finset.mem_univ i)⟩) (sub_self _)
  refine ⟨Finset.univ.filter fun i => t i = t i₀, ⟨i₀, by simp⟩, fun w hw => ?_⟩
  have hzeroImpl := hyT _ (hprodImpl S w hw)
  have hexpImpl : y ⬝ᵥ (fun i => (∏ s ∈ S, (t i - s)) * w i) =
      y i₀ * P₀ * ∑ i ∈ Finset.univ.filter fun i => t i = t i₀, w i := by
    rw [dotProduct, Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hP i]
    split_ifs with h
    · have hy : y i = y i₀ := add_left_cancel (show c + y i = c + y i₀ from h)
      rw [hy]
      ring
    · simp
  rw [hzeroImpl] at hexpImpl
  exact (mul_eq_zero.mp hexpImpl.symm).resolve_left (mul_ne_zero hi₀ hMvPolynomialOptionEquivPolynomial)

theorem succEmbMemUniv : NumberFieldSubmoduleCondition_12 := by
  intro n K _ _ T hT x _ hxTImpl hValuationLeOne
  obtain ⟨I, hI, hIT⟩ := hTtopFinrank hT
  refine hValuationLeOne (I.map (Fin.succEmb n)) (hI.map) ?_ ?_
  · intro h
    have h0 : (0 : Fin (n + 1)) ∈ I.map (Fin.succEmb n) := h ▸ Finset.mem_univ 0
    simp only [Finset.mem_map, Fin.coe_succEmb] at h0
    obtain ⟨i, _, hi⟩ := h0
    exact Fin.succ_ne_zero i hi
  · rw [Finset.sum_map]
    simpa using hIT _ hxTImpl

end ExplicitBounds.SubspaceTheorem
