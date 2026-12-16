import Mathlib
import P.SpecialClosureComplexity.AdicCongruenceSubgroups.Val

set_option autoImplicit false
noncomputable section
namespace PureShimura.AdicIndexBounds
open Matrix
open Polynomial

section maxGenEigenspaceInProof
variable {n : ℕ} (L : LieLattice n) {K : Type} [Field K] [CharZero K]

theorem xEqZero_61 (hk : (isKillingDistinct L K).det ≠ 0) {x : MatrixMvPolynomialCondition n K} (e : ad L K x = 0) : x = 0 :=
  eq_zero_of_mulVec_eq_zero hk (funext fun i => by
    have := PureShimura.L.traceIdentity (L := L) (Pi.single i 1) x
    rwa [e, mul_zero, trace_zero, single_dotProduct, one_mul] at this)

theorem commuteMulVecLin {a b : MatrixMvPolynomialCondition n K} (h : ad L K a *ᵥ b = 0) :
    Commute (ad L K a).mulVecLin (ad L K b).mulVecLin := by
  have := PureShimura.L.mulIdentity_3 (L := L) a b
  rw [h, PureShimura.L.valueEqZero] at this
  have e : ad L K a * ad L K b = ad L K b * ad L K a := sub_eq_zero.1 this.symm
  show (ad L K a).mulVecLin * (ad L K b).mulVecLin = (ad L K b).mulVecLin * (ad L K a).mulVecLin
  exact LinearMap.ext fun z => by
    simp only [Module.End.mul_apply, Matrix.mulVecLin_apply, mulVec_mulVec, e]

theorem endIsSemisimple_3 {c : ℕ} {a : MatrixMvPolynomialCondition n K} (hz : Zd L c a) : Module.End.IsSemisimple (ad L K a).mulVecLin := by
  classical
  refine Module.End.isSemisimple_of_squarefree_aeval_eq_zero
    (p := ∏ j ∈ Finset.Icc (-(c : ℤ)) c, (X - C ((j : ℤ) : K)))
    ((Polynomial.separable_prod_X_sub_C_iff'.2 fun x _ y _ h => Int.cast_injective h).squarefree) ?_
  have hle : (⊤ : Submodule K (MatrixMvPolynomialCondition n K)) ≤
      LinearMap.ker (aeval (ad L K a).mulVecLin (∏ j ∈ Finset.Icc (-(c : ℤ)) c, (X - C ((j : ℤ) : K)))) := by
    refine hz.symm.le.trans (iSup₂_le fun j hj => ?_)
    intro z hz'
    rw [LinearMap.mem_ker]
    by_cases z0 : z = 0
    · rw [z0, map_zero]
    rw [Module.End.aeval_apply_of_hasEigenvector (Module.End.hasEigenvector_iff.2 ⟨hz', z0⟩), Polynomial.eval_prod,
      Finset.prod_eq_zero (Finset.mem_Icc.2 (Set.mem_Icc.1 hj)) (by simp), zero_smul]
  exact LinearMap.ext fun z => LinearMap.mem_ker.1 (hle Submodule.mem_top)

theorem existsIcc_2 {c : ℕ} {a : MatrixMvPolynomialCondition n K} (hz : Zd L c a) {μ : K} {z : MatrixMvPolynomialCondition n K}
    (hm : z ∈ Module.End.eigenspace (ad L K a).mulVecLin μ) (z0 : z ≠ 0) :
    ∃ j ∈ Finset.Icc (-(c : ℤ)) c, μ = (j : K) := by
  by_contra hNeInProof
  push_neg at hNeInProof
  have ind := Module.End.eigenspaces_iSupIndep (ad L K a).mulVecLin
  have d := ind.disjoint_biSup (x := μ) (y := (Int.cast : ℤ → K) '' Set.Icc (-(c : ℤ)) c) (by
    rintro ⟨j, hj, e⟩; exact hNeInProof j (Finset.mem_Icc.2 (Set.mem_Icc.1 hj)) e.symm)
  rw [iSup_image] at d
  have e : (⨆ j ∈ Set.Icc (-(c : ℤ)) c, Module.End.eigenspace (ad L K a).mulVecLin (j : K)) = ⊤ := hz
  rw [e, disjoint_top] at d
  rw [d] at hm
  exact z0 ((Submodule.mem_bot K).1 hm)

end maxGenEigenspaceInProof

theorem subringCondition_10 : SubringCondition_3 := by
  intro n L K _ _ c S hk hS
  classical
  let f : S → Module.End K (MatrixMvPolynomialCondition n K) := fun a => (ad L K a.1).mulVecLin
  have hmaps : ∀ (i j : S) (φ : K), Set.MapsTo (f i) ((f j).maxGenEigenspace φ) ((f j).maxGenEigenspace φ) :=
    fun i j φ => Module.End.mapsTo_maxGenEigenspace_of_comm (commuteMulVecLin L ((hS j.1 j.2).2 i.1 i.2)) φ
  have hmgImpl : ∀ (a : S) (μ : K), (f a).maxGenEigenspace μ = (f a).eigenspace μ := fun a μ =>
    (endIsSemisimple_3 L (hS a.1 a.2).1).isFinitelySemisimple.maxGenEigenspace_eq_eigenspace μ
  have htop : ⨆ χ : S → K, ⨅ a, (f a).maxGenEigenspace (χ a) = ⊤ :=
    Module.End.iSup_iInf_maxGenEigenspace_eq_top_of_forall_mapsTo f hmaps fun a => by
      refine eq_top_iff.2 ((hS a.1 a.2).1.symm.le.trans (iSup₂_le fun j _ => ?_))
      exact Module.End.eigenspace_le_maxGenEigenspace.trans (le_iSup (fun μ => (f a).maxGenEigenspace μ) (j : K))
  have hind : iSupIndep fun χ : S → K => ⨅ a, (f a).maxGenEigenspace (χ a) :=
    Module.End.independent_iInf_maxGenEigenspace_of_forall_mapsTo f hmaps
  letI : Fintype {χ : S → K // ⨅ a, (f a).maxGenEigenspace (χ a) ≠ ⊥} := hind.fintypeNeBotOfFiniteDimensional
  have hcard : Fintype.card {χ : S → K // ⨅ a, (f a).maxGenEigenspace (χ a) ≠ ⊥} ≤ n := by
    have := hind.subtype_ne_bot_le_finrank
    rwa [Module.finrank_fin_fun] at this
  have hact : ∀ (χ : S → K) (a : S) (z : MatrixMvPolynomialCondition n K), z ∈ ⨅ a, (f a).maxGenEigenspace (χ a) →
      ad L K a.1 *ᵥ z = χ a • z := fun χ a z hz => by
    have h1 : z ∈ (f a).maxGenEigenspace (χ a) := (iInf_le (fun a => (f a).maxGenEigenspace (χ a)) a) hz
    rw [hmgImpl] at h1
    exact Module.End.mem_eigenspace_iff.1 h1
  have hvalImpl : ∀ (χ : {χ : S → K // ⨅ a, (f a).maxGenEigenspace (χ a) ≠ ⊥}) (a : S),
      ∃ j ∈ Finset.Icc (-(c : ℤ)) c, χ.1 a = (j : K) := fun χ a => by
    obtain ⟨z, hz, z0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot χ.2
    exact existsIcc_2 L (hS a.1 a.2).1 (Module.End.mem_eigenspace_iff.2 (hact χ.1 a z hz)) z0
  choose g hg hgeImpl using hvalImpl
  let Φ : S → ({χ : S → K // ⨅ a, (f a).maxGenEigenspace (χ a) ≠ ⊥} → Finset.Icc (-(c : ℤ)) c) :=
    fun a χ => ⟨g χ a, hg χ a⟩
  have hΦ : Function.Injective Φ := by
    intro a b hab
    have e : ∀ χ : {χ : S → K // ⨅ a, (f a).maxGenEigenspace (χ a) ≠ ⊥}, χ.1 a = χ.1 b := fun χ => by
      have := congrArg Subtype.val (congrFun hab χ)
      rw [hgeImpl χ a, hgeImpl χ b]
      exact congrArg (Int.cast : ℤ → K) this
    have hkerImpl : (⊤ : Submodule K (MatrixMvPolynomialCondition n K)) ≤ LinearMap.ker ((ad L K a.1 - ad L K b.1).mulVecLin) := by
      rw [← htop]
      refine iSup_le fun χ => ?_
      intro z hz
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, sub_mulVec, hact χ a z hz, hact χ b z hz]
      by_cases hχ : (⨅ a, (f a).maxGenEigenspace (χ a)) = ⊥
      · rw [hχ] at hz; rw [(Submodule.mem_bot K).1 hz]; simp
      · rw [show χ a = χ b from e ⟨χ, hχ⟩, sub_self]
    have hM : ad L K a.1 - ad L K b.1 = 0 := Matrix.ext_of_mulVec_single fun j => by
      rw [zero_mulVec]; exact LinearMap.mem_ker.1 (hkerImpl (Submodule.mem_top (x := Pi.single j 1)))
    exact Subtype.ext (sub_eq_zero.1 (xEqZero_61 L hk (by rw [PureShimura.L.subIdentity]; exact hM)))
  haveI : Finite S := Finite.of_injective Φ hΦ
  rw [← (Set.toFinite S).cast_ncard_eq, ← Nat.card_coe_set_eq]
  have h1 := Nat.card_le_card_of_injective Φ hΦ
  rw [Nat.card_fun, Nat.card_eq_fintype_card (α := {χ : S → K // ⨅ a, (f a).maxGenEigenspace (χ a) ≠ ⊥}),
    Nat.card_eq_fintype_card (α := Finset.Icc (-(c : ℤ)) c),
    Fintype.card_coe, Int.card_Icc] at h1
  have h2 : (↑c + 1 - -↑c : ℤ).toNat = 2 * c + 1 := by omega
  rw [h2] at h1
  exact_mod_cast h1.trans (Nat.pow_le_pow_right (by omega) hcard)

end PureShimura.AdicIndexBounds
