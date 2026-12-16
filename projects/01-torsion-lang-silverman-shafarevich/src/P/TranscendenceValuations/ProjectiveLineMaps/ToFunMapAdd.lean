import Mathlib
import P.TranscendenceValuations.ProjectiveLineMaps.BinaryPolynomial2
import P.TranscendenceValuations.ProjectiveLineMaps.DegreeLTEvalEval

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ProjectiveLineDynamics

open Polynomial

namespace C

section Helpers

variable {L : Type} [Field L]

noncomputable def toFunMapAdd_26 : L[X][X] →ₗ[L] (L × L → L) where
  toFun G := ProjectiveLineDynamics.ev G
  map_add' G H := by
    funext z
    exact evalEval_add _ _ G H
  map_smul' c G := by
    funext z
    simp [ProjectiveLineDynamics.ev, evalEval_smul]

theorem degreeLTEq (G : L[X][X]) : toFunMapAdd_26 G = ProjectiveLineDynamics.ev G := rfl

theorem submoduleIdentity_202 (p q : ℕ) : ProjectiveLineDynamics.submoduleInProof_219 L p q = (submoduleInProof_341 (L := L) p q).map toFunMapAdd_26 := by
  unfold ProjectiveLineDynamics.submoduleInProof_219
  have : (ProjectiveLineDynamics.ev '' (box p q : Set L[X][X])) =
      (toFunMapAdd_26 : L[X][X] →ₗ[L] (L × L → L)) '' ((submoduleInProof_341 (L := L) p q : Set L[X][X])) := rfl
  rw [this, Submodule.span_image, Submodule.span_eq]

theorem boxIff {p q : ℕ} {φ : L × L → L} :
    φ ∈ ProjectiveLineDynamics.submoduleInProof_219 L p q ↔ ∃ G ∈ box p q, ProjectiveLineDynamics.ev G = φ := by
  rw [submoduleIdentity_202, Submodule.mem_map]
  exact Iff.rfl

theorem finrankIdentity_119 (Z : Finset (L × L)) (p q : ℕ) :
    ProjectiveLineDynamics.finrankLeMinpoly (ProjectiveLineDynamics.submoduleInProof_219 L p q) Z = Module.finrank L (submoduleInProof_413 (Z : Set (L × L)) p q) := by
  unfold ProjectiveLineDynamics.finrankLeMinpoly
  rw [submoduleIdentity_202, ← Submodule.map_comp]
  rfl

theorem finrankEqAdd_8 (S : Set (L × L)) (p q : ℕ)
    (h : ∀ G ∈ box p q, (∀ z ∈ S, G.evalEval z.1 z.2 = 0) → G = 0) :
    Module.finrank L (submoduleInProof_413 S p q) = (p + 1) * (q + 1) := by
  obtain ⟨T, hT, hrange⟩ : ∃ T : submoduleInProof_341 (L := L) p q →ₗ[L] (S → L),
      (∀ G, T G = derivationInProof_24 S (G : L[X][X])) ∧ LinearMap.range T = submoduleInProof_413 S p q :=
    ⟨(derivationInProof_24 S).comp (submoduleInProof_341 p q).subtype, fun G => rfl, by
      rw [LinearMap.range_comp, Submodule.range_subtype]
      rfl⟩
  have hinj : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro G hG
    apply Subtype.ext
    exact h G (submoduleIffBox.mp G.2) (fun z hz => by
      have := congrFun hG ⟨z, hz⟩
      rw [hT] at this
      exact this)
  rw [← hrange, LinearMap.finrank_range_of_inj hinj, ProjectiveLineDynamics.addSubgroupToAffine]

theorem evalEvalEqBivariate (G : L[X][X]) (x y : L) :
    G.evalEval x y = ((Bivariate.swap G).map (evalRingHom y)).eval x := by
  rw [evalRingHomEqEvalEval, bivariateEqEvalEval]

theorem bivariateBound (G : L[X][X]) (y : L) :
    ((Bivariate.swap G).map (evalRingHom y)).natDegree ≤ mvPolynomialLeOne G :=
  natDegree_map_le

theorem finrankEqAdd_10 {p q : ℕ} (A : Finset L) (hA : p < A.card) (y : L) :
    Module.finrank L (submoduleInProof_413 ((A ×ˢ {y} : Finset (L × L)) : Set (L × L)) p q) = p + 1 := by
  set S : Set (L × L) := ((A ×ˢ {y} : Finset (L × L)) : Set (L × L))
  obtain ⟨T, hT, hrange⟩ : ∃ T : degreeLT L (p + 1) →ₗ[L] (S → L),
      (∀ g, T g = derivationInProof_24 S (C (g : L[X]))) ∧
        LinearMap.range T = (degreeLT L (p + 1)).map ((derivationInProof_24 S).comp toFunMapAdd_6) :=
    ⟨((derivationInProof_24 S).comp toFunMapAdd_6).comp (degreeLT L (p + 1)).subtype, fun g => rfl, by
      rw [LinearMap.range_comp, Submodule.range_subtype]⟩
  have hS : ∀ z ∈ S, z.2 = y ∧ z.1 ∈ A := by
    intro z hz
    simp only [S, Finset.coe_product, Finset.coe_singleton, Set.mem_prod, Finset.mem_coe,
      Set.mem_singleton_iff] at hz
    exact ⟨hz.2, hz.1⟩
  have heq : submoduleInProof_413 S p q = (degreeLT L (p + 1)).map ((derivationInProof_24 S).comp toFunMapAdd_6) := by
    apply le_antisymm
    · intro f hf
      obtain ⟨G, hG, rfl⟩ := Submodule.mem_map.mp hf
      refine Submodule.mem_map.mpr ⟨(Bivariate.swap G).map (evalRingHom y), ?_, ?_⟩
      · rw [mem_degreeLT]
        have hd : ((Bivariate.swap G).map (evalRingHom y)).natDegree ≤ p :=
          (bivariateBound G y).trans (submoduleIffBox.mp hG).1
        exact degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_of_le hd)
      · funext z
        obtain ⟨hz2, -⟩ := hS z z.2
        show (C ((Bivariate.swap G).map (evalRingHom y))).evalEval (z : L × L).1 (z : L × L).2 =
          G.evalEval (z : L × L).1 (z : L × L).2
        rw [evalEval_C, evalEvalEqBivariate G _ _, hz2]
    · intro f hf
      obtain ⟨g, hg, rfl⟩ := Submodule.mem_map.mp hf
      refine Submodule.mem_map.mpr ⟨C g, ?_, rfl⟩
      exact boxInclusion le_rfl (Nat.zero_le q) (boxMembership_3 (natDegreeLeP hg))
  have hinj : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro g hg
    apply Subtype.ext
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ A
    · intro x hx
      have hxS : (x, y) ∈ S := by
        simp [S, hx]
      have := congrFun hg ⟨(x, y), hxS⟩
      rw [hT] at this
      change (C (g : L[X])).evalEval x y = 0 at this
      rwa [evalEval_C] at this
    · exact (natDegreeLeP g.2).trans_lt hA
  rw [heq, ← hrange, LinearMap.finrank_range_of_inj hinj,
    (Polynomial.degreeLTEquiv L (p + 1)).finrank_eq, Module.finrank_fin_fun]

end Helpers

theorem mvPolynomialInProof_489 : ProjectiveLineDynamics.mvPolynomialInProof_2.BoxSwapCondition := by
  intro L _ p q p' q' G H
  refine ⟨fun hG hH => mulMemBox hG hH, fun hG hH => (submoduleInProof_341 p q).add_mem hG hH,
    fun c hG => (submoduleInProof_341 p q).smul_mem c hG, bivariateIffBox.symm,
    fun hG hH => ⟨mulEqAdd_36 hG hH, mulEqAdd_16 hG hH⟩,
    ⟨fun h => ⟨h.2, coeffIff_6.mp h.1⟩, fun h => ⟨coeffIff_6.mpr h.2, h.1⟩⟩,
    fun z => bivariateEqEvalEval _ _ G, bivariateIdentity_2 G, bivariateIdentity G, fun m h => bivariateIffSubmodule.mpr h, ?_,
    fun φ => boxIff⟩
  have : Submodule.span L (box p q : Set L[X][X]) = submoduleInProof_341 p q :=
    Submodule.span_eq (submoduleInProof_341 p q)
  rw [this, ProjectiveLineDynamics.addSubgroupToAffine]

theorem mvPolynomialInProof_624 : ProjectiveLineDynamics.mvPolynomialInProof_2.SubmodulePtsCondition := by
  intro L _ m submoduleInProof x submoduleInProof_682
  classical
  have hNeInProof : ProjectiveLineDynamics.ringHomBound submoduleInProof x ≠ 0 := submoduleNeZero submoduleInProof_682 x
  refine ⟨hNeInProof, ?_, ?_⟩
  · unfold ProjectiveLineDynamics.pts
    exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans natDegree_map_le)
  · intro y
    unfold ProjectiveLineDynamics.pts
    simp only [Multiset.mem_toFinset]
    rw [mem_roots hNeInProof, IsRoot.def]
    exact evalRingHomEqEvalEval x y submoduleInProof ▸ Iff.rfl

theorem mvPolynomialInProof_487 : ProjectiveLineDynamics.mvPolynomialInProof_2.CardBoxCondition_2 := by
  intro L _ p q A B hA
  refine ⟨fun hB => ⟨?_, ?_⟩, fun y => ⟨?_, ?_⟩⟩
  · intro G hG h
    exact gEqZero_3 hG A B (by omega) (by omega)
      (fun x hx y hy => h (x, y) (Finset.mem_product.mpr ⟨hx, hy⟩))
  · rw [finrankIdentity_119]
    apply finrankEqAdd_8
    intro G hG h
    exact gEqZero_3 hG A B (by omega) (by omega)
      (fun x hx y hy => h (x, y) (by
        rw [Finset.mem_coe, Finset.mem_product]
        exact ⟨hx, hy⟩))
  · rw [finrankIdentity_119]
    exact finrankEqAdd_10 A hA y
  · intro G hG h x
    have hg : (Bivariate.swap G).map (evalRingHom y) = 0 := by
      apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ A
      · intro x' hx'
        rw [← evalEvalEqBivariate]
        exact h x' hx'
      · exact ((bivariateBound G y).trans hG.1).trans_lt hA
    show G.evalEval x y = 0
    rw [evalEvalEqBivariate, hg, eval_zero]

theorem mvPolynomialInProof_462 : ProjectiveLineDynamics.mvPolynomialInProof_2.SubmoduleSpanCondition_25 := by
  intro L ι _ k g g' hg hg'
  rw [submoduleIdentity_202, ← submoduleIdentity_113 g g' hg hg', Submodule.map_span, ← Set.range_comp]
  congr 2
  funext a z
  simp [degreeLTEq, ProjectiveLineDynamics.ev, evalEval_mul, evalEval_C, evalEval_map_C]

end C

theorem C.finBasisUniv : ProjectiveLineDynamics.mvPolynomialInProof_2.MvPolynomialAlgebraicNumbers := by
  intro L W _ _ _ _ submoduleInProof p q ψ submoduleInProof_682 hp hq hps hW
  refine ProjectiveLineDynamics.MvPolynomialAlgebraicNumbers submoduleInProof_682 hp hq ψ hps ?_
  have hYX : (p + 1 - mvPolynomialLeOne submoduleInProof) * (q + 1 - natDegreeInProof_2 submoduleInProof) ≤ (p + 1) * (q + 1) :=
    Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)
  generalize (p + 1) * (q + 1) = X at hW hYX ⊢
  generalize (p + 1 - mvPolynomialLeOne submoduleInProof) * (q + 1 - natDegreeInProof_2 submoduleInProof) = Y at hW hYX ⊢
  generalize Module.finrank L W = F at hW ⊢
  omega

theorem C.mvPolynomialInProof_355 : ProjectiveLineDynamics.mvPolynomialInProof_2.C2Impl := by
  intro L _ m p q submoduleInProof G Z submoduleInProof_682 hG hdvd hZImpl
  exact ProjectiveLineDynamics.C2Impl submoduleInProof_682 hG hdvd Z hZImpl

theorem C.addGt_8 : ProjectiveLineDynamics.mvPolynomialInProof_2.fEqFinrank := by
  intro L _ m k submoduleInProof Z submoduleInProof_682 hk hZImpl hcard
  have h := (ProjectiveLineDynamics.fEqFinrank submoduleInProof_682 (Z := (Z : Set (L × L))) (fun z hz => hZImpl z hz) Z subset_rfl hcard hk).2
  have hab : mvPolynomialLeOne submoduleInProof * natDegreeInProof_2 submoduleInProof ≤ (mvPolynomialLeOne submoduleInProof + natDegreeInProof_2 submoduleInProof) * (k + 1) :=
    Nat.mul_le_mul (Nat.le_add_right _ _) (by have := submoduleInProof_682.2.2.2.2; omega)
  rw [C.finrankIdentity_119, h]
  exact Nat.sub_add_cancel hab

end ProjectiveLineDynamics
