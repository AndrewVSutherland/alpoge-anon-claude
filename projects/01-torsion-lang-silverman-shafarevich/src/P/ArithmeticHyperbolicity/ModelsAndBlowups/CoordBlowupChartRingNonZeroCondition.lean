import P.ArithmeticHyperbolicity.ModelsAndBlowups.CoordBlowupChartRing
import P.ArithmeticHyperbolicity.ModelsAndBlowups.ExistsPowMulMemOfMemMap

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace Arithmetic.Hyperbolic.IsOpenImmersionIdealSheafDataTheory

variable {k K : Type} [Field k] [Field K] [Algebra k K] {X X' : Scheme.{0}}

def CoordBlowupChartRingNonZeroCondition (π : X' ⟶ X) {A : Type} [CommRing A] (ι : Spec (CommRingCat.of A) ⟶ X)
    [IsOpenImmersion ι] {n : ℕ} (am : Fin n → A) (l : Fin n) (W : X'.Opens)
    (hW : W ≤ π ⁻¹ᵁ (ι ''ᵁ ⊤)) : Prop :=
  (coordBlowupChartRing π ι W hW).hom (am l) ∈ nonZeroDivisors Γ(X', W) ∧
    ∀ m, (coordBlowupChartRing π ι W hW).hom (am l) ∣ (coordBlowupChartRing π ι W hW).hom (am m)

theorem basicOpenBasicOpenLe {π : X' ⟶ X} {J : X.IdealSheafData} {A : Type} [CommRing A]
    {ι : Spec (CommRingCat.of A) ⟶ X} [IsOpenImmersion ι] {n : ℕ} {am : Fin n → A}
    (hJImpl : idealMvPolynomial_12 J ι = Ideal.span (Set.range am)) (W₀ : X'.affineOpens)
    (monicInProof_36 : W₀.1 ≤ π ⁻¹ᵁ (ι ''ᵁ ⊤)) (f : Γ(X', W₀)) (hf : f ∈ nonZeroDivisors Γ(X', W₀))
    (hidImpl : (J.comap π).ideal W₀ = Ideal.span {f}) (l : Fin n) (v : Γ(X', W₀))
    (hvImpl : (coordBlowupChartRing π ι W₀.1 monicInProof_36).hom (am l) = v * f) :
    CoordBlowupChartRingNonZeroCondition π ι am l (X'.basicOpen v) ((X'.basicOpen_le v).trans monicInProof_36) := by
  set realInProof_3 := coordBlowupChartRing π ι W₀.1 monicInProof_36 with hθ₀
  have hres := coordBlowupChartRingIdentity π ι (X'.basicOpen_le v) monicInProof_36
  set res := X'.presheaf.map (homOfLE (X'.basicOpen_le v)).op with resPresheaf
  have hθ : ∀ a : A, (coordBlowupChartRing π ι (X'.basicOpen v) ((X'.basicOpen_le v).trans monicInProof_36)).hom a =
      res.hom (realInProof_3.hom a) := by
    intro a
    rw [hres]
    rfl
  have hu : IsUnit (res.hom v) := X'.toRingedSpace.isUnit_res_basicOpen v
  have hfW : res.hom f ∈ nonZeroDivisors Γ(X', X'.basicOpen v) := by
    have := W₀.2.isLocalization_basicOpen v
    exact IsLocalization.nonZeroDivisors_le_comap (Submonoid.powers v) Γ(X', X'.basicOpen v) hf
  have hRealEqMul : ∀ m, ∃ s : Γ(X', W₀), realInProof_3.hom (am m) = s * f := by
    intro m
    have hmem : realInProof_3.hom (am m) ∈ (J.comap π).ideal W₀ := by
      rw [comapEqCoordBlowupChartRing J π ι W₀ monicInProof_36, hJImpl]
      exact Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨m, rfl⟩)
    rw [hidImpl, Ideal.mem_span_singleton'] at hmem
    obtain ⟨s, hs⟩ := hmem
    exact ⟨s, hs.symm⟩
  have hl : (coordBlowupChartRing π ι (X'.basicOpen v) ((X'.basicOpen_le v).trans monicInProof_36)).hom (am l) =
      res.hom v * res.hom f := by
    rw [hθ, hvImpl, map_mul]
  refine ⟨?_, fun m => ?_⟩
  · rw [hl]
    exact mul_mem hu.mem_nonZeroDivisors hfW
  · rw [hl, hu.mul_left_dvd]
    obtain ⟨s, hs⟩ := hRealEqMul m
    rw [hθ, hs, map_mul]
    exact dvd_mul_left _ _

theorem valueNeZero_128 {π : X' ⟶ X} {J : X.IdealSheafData} (hπ : FunctorialResolution.IsBlowupAlongIdealSheaf π J)
    {A : Type} [CommRing A] {ι : Spec (CommRingCat.of A) ⟶ X} [IsOpenImmersion ι] {n : ℕ}
    {am : Fin n → A} (hJImpl : idealMvPolynomial_12 J ι = Ideal.span (Set.range am)) {x' : X'}
    (hx : x' ∈ π ⁻¹ᵁ (ι ''ᵁ ⊤)) :
    ∃ (l : Fin n) (W : X'.Opens) (_ : IsAffineOpen W) (hW : W ≤ π ⁻¹ᵁ (ι ''ᵁ ⊤)),
      x' ∈ W ∧ CoordBlowupChartRingNonZeroCondition π ι am l W hW ∧ am l ≠ 0 := by
  obtain ⟨W₀, f, hBasicOpen, monicInProof_36, hf, hidImpl⟩ := nonZeroDivisorsEqIdeal hπ.1 hx
  set realInProof_3 := coordBlowupChartRing π ι W₀.1 monicInProof_36 with hθ₀
  have hmemI : ∀ m, realInProof_3.hom (am m) ∈ (J.comap π).ideal W₀ := by
    intro m
    rw [comapEqCoordBlowupChartRing J π ι W₀ monicInProof_36, hJImpl]
    exact Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨m, rfl⟩)
  have hRealEqMul : ∀ m, ∃ s : Γ(X', W₀), realInProof_3.hom (am m) = s * f := by
    intro m
    have hmem := hmemI m
    rw [hidImpl, Ideal.mem_span_singleton'] at hmem
    obtain ⟨s, hs⟩ := hmem
    exact ⟨s, hs.symm⟩
  choose s hs using hRealEqMul
  have hfI : f ∈ (J.comap π).ideal W₀ := by
    rw [hidImpl]
    exact Ideal.mem_span_singleton_self f
  rw [comapEqCoordBlowupChartRing J π ι W₀ monicInProof_36, hJImpl, Ideal.map_span, ← Set.range_comp,
    Ideal.mem_span_range_iff_exists_fun] at hfI
  obtain ⟨r, hr⟩ := hfI
  have hsum : (∑ m, r m * s m) * f = 1 * f := by
    rw [one_mul, Finset.sum_mul]
    conv_rhs => rw [← hr]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Function.comp_apply, mul_assoc]
    exact congrArg (r m * ·) (hs m).symm
  have honeImpl : ∑ m, r m * s m = 1 :=
    (mem_nonZeroDivisors_iff_right.mp hf) _ (by rw [sub_mul, hsum, sub_self]) |> sub_eq_zero.mp
  have hspanImpl : Ideal.span (Set.range s) = ⊤ := by
    rw [Ideal.eq_top_iff_one, ← honeImpl]
    exact Ideal.sum_mem _ fun m _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨m, rfl⟩)
  have hcov := iSup_basicOpen_of_span_eq_top W₀.1 (Set.range s) hspanImpl
  rw [← hcov] at hBasicOpen
  simp only [TopologicalSpace.Opens.mem_iSup, Set.mem_range] at hBasicOpen
  obtain ⟨_, ⟨l, rfl⟩, hxl⟩ := hBasicOpen
  have hN := basicOpenBasicOpenLe hJImpl W₀ monicInProof_36 f hf hidImpl l (s l) (hs l)
  refine ⟨l, X'.basicOpen (s l), W₀.2.basicOpen (s l), _, hxl, hN, fun h0 => ?_⟩
  have h0Impl := hN.1
  rw [h0, map_zero] at h0Impl
  have hsub : Subsingleton Γ(X', X'.basicOpen (s l)) := by
    refine ⟨fun a b => ?_⟩
    have ha := (mem_nonZeroDivisors_iff_right.mp h0Impl) a (mul_zero a)
    have hb := (mem_nonZeroDivisors_iff_right.mp h0Impl) b (mul_zero b)
    rw [ha, hb]
  have h10Impl : (1 : Γ(X', X'.basicOpen (s l))) = 0 := Subsingleton.elim _ _
  have := congrArg (X'.presheaf.germ (X'.basicOpen (s l)) x' hxl).hom h10Impl
  rw [map_one, map_zero] at this
  exact one_ne_zero this

end Arithmetic.Hyperbolic.IsOpenImmersionIdealSheafDataTheory
