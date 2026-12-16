module

public import Mathlib

@[expose] public section

open Filter Finsupp

open scoped BigOperators

noncomputable section

namespace ArithmeticProofFramework.ResidueGeometry.SymmCompCompSymmTheory

section Reduction

variable {R K : Type} [CommRing R] [CommRing K] (φ : R →+* K)

def grpOver (a : ℕ →₀ R) : ℕ →₀ K := a.mapRange φ φ.map_zero

def endInProof_16 (f : Module.End R (ℕ →₀ R)) : Module.End K (ℕ →₀ K) :=
  linearCombination K fun l => grpOver φ (f (single l 1))

theorem grpOverIdentity_27 (a b : ℕ →₀ R) : grpOver φ (a + b) = grpOver φ a + grpOver φ b := by ext; simp [grpOver]

theorem grpOverEqStar (c : R) (a : ℕ →₀ R) : grpOver φ (c • a) = φ c • grpOver φ a := by
  ext; simp [grpOver]

theorem grpOverEqSingle (l : ℕ) (c : R) : grpOver φ (single l c) = single l (φ c) := by
  simp [grpOver]

theorem singleEqGrpOver (f : Module.End R (ℕ →₀ R)) (l : ℕ) :
    endInProof_16 φ f (single l 1) = grpOver φ (f (single l 1)) := by
  simp [endInProof_16]

theorem grpOverIdentity_15 (f : Module.End R (ℕ →₀ R)) (a : ℕ →₀ R) :
    endInProof_16 φ f (grpOver φ a) = grpOver φ (f a) := by
  induction a using Finsupp.induction_linear with
  | zero => simp [grpOver]
  | add x y hx hy => rw [grpOverIdentity_27, map_add, hx, hy, map_add, grpOverIdentity_27]
  | single l c =>
    rw [grpOverEqSingle, ← smul_single_one, map_smul, singleEqGrpOver, ← smul_single_one _ c, map_smul,
      grpOverEqStar]

theorem oneIdentity_99 : endInProof_16 φ 1 = 1 :=
  Finsupp.basisSingleOne.ext fun l => by simp [singleEqGrpOver, grpOverEqSingle]

theorem mulIdentity_487 (f f' : Module.End R (ℕ →₀ R)) : endInProof_16 φ (f * f') = endInProof_16 φ f * endInProof_16 φ f' :=
  Finsupp.basisSingleOne.ext fun l => by simp [singleEqGrpOver, grpOverIdentity_15]

theorem linearMapIdentity_29 {f f' : Module.End R (ℕ →₀ R)} (h : f ∘ₗ f' = LinearMap.id) :
    endInProof_16 φ f ∘ₗ endInProof_16 φ f' = LinearMap.id :=
  (mulIdentity_487 φ f f').symm.trans (by rw [show f * f' = 1 from h, oneIdentity_99]; rfl)

def linearEquivOfLinearMap (g : (ℕ →₀ R) ≃ₗ[R] (ℕ →₀ R)) : (ℕ →₀ K) ≃ₗ[K] (ℕ →₀ K) :=
  LinearEquiv.ofLinearMap (endInProof_16 φ g.toLinearMap) (endInProof_16 φ g.symm.toLinearMap)
    (linearMapIdentity_29 φ g.comp_symm) (linearMapIdentity_29 φ g.symm_comp)

theorem toLinearMapIdentity_4 (g : (ℕ →₀ R) ≃ₗ[R] (ℕ →₀ R)) (a : ℕ →₀ K) :
    linearEquivOfLinearMap φ g a = endInProof_16 φ g.toLinearMap a := by
  rfl

structure SecNilIsNilpotentSecData where
  sec : K → R
  hSecEqZero : sec 0 = 0
  mvPowerSeriesMembership : sec 1 = 1
  hSecEqC : ∀ c, φ (sec c) = c
  π : R
  nil : IsNilpotent π
  dvd : ∀ x, φ x = 0 → π ∣ x

variable {φ} (T : SecNilIsNilpotentSecData φ)

def SecNilIsNilpotentSecData.lift (a : ℕ →₀ K) : ℕ →₀ R := a.mapRange T.sec T.hSecEqZero

theorem SecNilIsNilpotentSecData.grpOverEqA (a : ℕ →₀ K) : grpOver φ (T.lift a) = a := by
  ext; simp [grpOver, SecNilIsNilpotentSecData.lift, T.hSecEqC]

theorem SecNilIsNilpotentSecData.liftEqSingle (l : ℕ) : T.lift (single l 1) = single l 1 := by
  simp [SecNilIsNilpotentSecData.lift, T.mvPowerSeriesMembership]

theorem SecNilIsNilpotentSecData.liftSubsetSupport (a : ℕ →₀ K) : (T.lift a).support ⊆ a.support :=
  support_mapRange

theorem SecNilIsNilpotentSecData.existsAlgebraMapRange {a : ℕ →₀ R} (h : grpOver φ a = 0) : ∃ b, a = T.π • b := by
  choose c hc using fun n => T.dvd (a n) (by simpa [grpOver] using congr(($h) n))
  refine ⟨a.sum fun n _ => single n (c n), ?_⟩
  conv_lhs => rw [← a.sum_single]
  rw [Finsupp.smul_sum]; exact Finsupp.sum_congr fun n _ => by rw [smul_single, hc n, smul_eq_mul]

include T in
theorem SecNilIsNilpotentSecData.isUnitInProof_43 {f : Module.End R (ℕ →₀ R)} (h : endInProof_16 φ f = 1) : IsUnit f := by
  choose g hg using fun a => T.existsAlgebraMapRange (a := (f - 1) a) <| by
    have e := grpOverIdentity_15 φ f a; rw [h] at e; ext n; simpa [grpOver, sub_eq_zero] using congr($e n).symm
  have e : f - 1 = T.π • linearCombination R fun l => g (single l 1) :=
    Finsupp.basisSingleOne.ext fun l => (hg _).trans (by simp)
  simpa using (show IsNilpotent (f - 1) by
    rw [e, Algebra.smul_def]
    exact (Algebra.commute_algebraMap_left _ _).isNilpotent_mul_right (T.nil.map _)).isUnit_one_add

include T in
theorem SecNilIsNilpotentSecData.algebraMapEqAeval (h : (ℕ →₀ K) ≃ₗ[K] (ℕ →₀ K)) (v : ℕ → ℕ →₀ R)
    (hvImpl : ∀ l, grpOver φ (v l) = h (single l 1)) :
    ∃ g : (ℕ →₀ R) ≃ₗ[R] (ℕ →₀ R), linearEquivOfLinearMap φ g = h ∧ ∀ l, g (single l 1) = v l := by
  let F := linearCombination R v
  let G := linearCombination R fun l => T.lift (h.symm (single l 1))
  have hF : endInProof_16 φ F = h.toLinearMap :=
    Finsupp.basisSingleOne.ext fun l => by simp [singleEqGrpOver, F, hvImpl]
  have hG : endInProof_16 φ G = h.symm.toLinearMap :=
    Finsupp.basisSingleOne.ext fun l => by simp [singleEqGrpOver, G, T.grpOverEqA]
  have u1 := T.isUnitInProof_43 (f := G * F) (by rw [mulIdentity_487, hG, hF]; ext; simp)
  have primrecGtUnpair := T.isUnitInProof_43 (f := F * G) (by rw [mulIdentity_487, hG, hF]; ext; simp)
  rw [Module.End.isUnit_iff] at u1 primrecGtUnpair
  let g := LinearEquiv.ofBijective F ⟨Function.Injective.of_comp (f := ⇑G) u1.injective,
    Function.Surjective.of_comp (g := ⇑G) primrecGtUnpair.surjective⟩
  exact ⟨g, LinearEquiv.ext fun a => congr($hF a), fun l => show F (single l 1) = v l by simp [F]⟩

end Reduction

private theorem basisIdentity_7 {K V ι : Type} [Field K] [AddCommGroup V] [Module K V] {v : ι → V}
    (hs : LinearIndependent K v) (l : ι) : Module.Basis.sumExtend hs (Sum.inl l) = v l := by
  simp [Module.Basis.sumExtend]; rfl

theorem atTopIdentity_3 {K σ : Type} [Field K] [Finite σ] (a : σ → ℕ →₀ K)
    (h : LinearIndependent K a) (i : σ ↪ ℕ) : ∃ g : (ℕ →₀ K) ≃ₗ[K] (ℕ →₀ K),
      (∀ᶠ n in atTop, g (single n 1) = single n 1) ∧ ∀ l, g (single (i l) 1) = a l := by
  classical
  obtain ⟨M, hM⟩ :=
    (Set.finite_iUnion fun l => ((a l).support.finite_toSet).insert (i l)).bddAbove
  set W := supported K K (Set.Iic M)
  set U := supported K K (Set.Iic M)ᶜ
  have : Module.Finite K W := by
    have := (Set.finite_Iic M).to_subtype
    exact Module.Finite.equiv (supportedEquivFinsupp _).symm
  have hWU : IsCompl W U := ⟨disjoint_supported_supported disjoint_compl_right,
    codisjoint_iff.2 (by rw [← supported_union, Set.union_compl_self, supported_univ])⟩
  let A : σ → W := fun l => ⟨a l, (mem_supported _ _).2 fun n hn =>
    hM (Set.mem_iUnion.2 ⟨l, Set.mem_insert_of_mem _ hn⟩)⟩
  let B : σ → W := fun l => ⟨single (i l) 1,
    single_mem_supported K 1 (hM (Set.mem_iUnion.2 ⟨l, Set.mem_insert ..⟩))⟩
  have hA : LinearIndependent K A := .of_comp W.subtype h
  have hB : LinearIndependent K B := .of_comp W.subtype
    (Finsupp.basisSingleOne.linearIndependent.comp i i.injective)
  let bAImpl := Module.Basis.sumExtend hA
  let addBound_13 := Module.Basis.sumExtend hB
  have := Module.Finite.finite_basis bAImpl; have := Module.Finite.finite_basis addBound_13
  have := Finite.sum_right σ (β := Module.Basis.sumExtendIndex hA)
  have := Finite.sum_right σ (β := Module.Basis.sumExtendIndex hB)
  have hc := Nat.card_congr (addBound_13.indexEquiv bAImpl)
  rw [Nat.card_sum, Nat.card_sum, Nat.add_left_cancel_iff] at hc
  obtain ⟨τ⟩ := Finite.card_eq.1 hc
  let P := W.prodEquivOfIsCompl U hWU
  let f := addBound_13.equiv bAImpl ((Equiv.refl σ).sumCongr τ)
  refine ⟨P.symm.trans ((f.prodCongr (LinearEquiv.refl K U)).trans P),
    eventually_atTop.2 ⟨M + 1, fun n hn => ?_⟩, fun l => ?_⟩
  · have e := Submodule.prodEquivOfIsCompl_symm_apply_right W U hWU
      ⟨single n 1, single_mem_supported K 1 (by simp; omega)⟩
    simp only [LinearEquiv.trans_apply] at e ⊢; rw [e]; simp [P]
  · have e := Submodule.prodEquivOfIsCompl_symm_apply_left W U hWU (B l)
    have hf : f (B l) = A l := by
      rw [← basisIdentity_7 hB, Module.Basis.equiv_apply]; exact basisIdentity_7 _ l
    simp only [LinearEquiv.trans_apply] at e ⊢; rw [e]; simp [P, hf, A]

end ArithmeticProofFramework.ResidueGeometry.SymmCompCompSymmTheory
