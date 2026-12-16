import P.ShafarevichVarieties.AlternantForms.DeriveConstantRatioFlowData
import P.ShafarevichVarieties.SmallHeightTwists.AlgebraicClosureExistsDegreeEqOfMemLifts
set_option autoImplicit false

open MvPolynomial NumberField SmoothHypersurfaces

namespace ProjectiveVarieties
namespace LieMatrixCondition
open SmoothHypersurfaces.matrixCondition_9

theorem memSupportIffCoeffSum {s N d : ℕ} {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (x : elimInr_3 s N d → A) : map f (elimInrMonomial x) = elimInrMonomial fun α => f (x α) :=
  (map_sum _ _ _).trans (Finset.sum_congr rfl fun _ _ => map_monomial _ _ _)

attribute [local irreducible] elimInr_3 elimInrMonomial aevalInProof

theorem finsuppAntidiagIffDegree {L : Type} [Field L] {A B : ℝ} {t : L} (l : A ≤ B) (s : CardNatAbsCondition A t) : CardNatAbsCondition B t :=
  ⟨s.1.imp fun _ k => ⟨k.1, k.2.1.trans l, k.2.2⟩, fun ι => (s.2 ι).trans l⟩

theorem existsMvPolynomialAeval (constantCoeffEqAdd : AevalCondition_4) {s N n d a b : ℕ} {θ : AddSubmonoidIsFormCondition N (CardZModCondition s N d)} (𝒞 : FrameTopSideSideData s N n d a b θ) {K : Type} [Field K] [CharZero K]
    (x : elimInr_3 s N d → K) (top : IntermediateField.adjoin ℚ (Set.range x) = ⊤) (valuationIdentity_7 : ¬ 𝒞.P K (elimInrMonomial x)) :
    ∃ u : MvPolynomial (elimInr_3 s N d) ℚ, aeval x u ≠ 0 ∧ ∀ (F : Type) [Field F] [CharZero F] (y : elimInr_3 s N d → F),
      (∀ P : MvPolynomial (elimInr_3 s N d) ℚ, aeval x P = 0 → aeval y P = 0) → aeval y u ≠ 0 → ¬ 𝒞.P F (elimInrMonomial y) := by
  let f : MvPolynomial (elimInr_3 s N d) ℚ →+* K := (aeval x : MvPolynomial (elimInr_3 s N d) ℚ →ₐ[ℚ] K).toRingHom
  letI : Algebra (MvPolynomial (elimInr_3 s N d) ℚ ⧸ RingHom.ker f) K := (RingHom.kerLift f).toAlgebra
  have am : ∀ P, algebraMap (MvPolynomial (elimInr_3 s N d) ℚ ⧸ RingHom.ker f) K (Ideal.Quotient.mk _ P) = aeval x P := fun P => RingHom.kerLift_mk f P
  haveI := RingHom.ker_isPrime f
  haveI : CharZero (MvPolynomial (elimInr_3 s N d) ℚ ⧸ RingHom.ker f) := RingHom.charZero (RingHom.kerLift f)
  haveI : FaithfulSMul (MvPolynomial (elimInr_3 s N d) ℚ ⧸ RingHom.ker f) K :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (RingHom.kerLift_injective f)
  haveI : IsFractionRing (MvPolynomial (elimInr_3 s N d) ℚ ⧸ RingHom.ker f) K := IsFractionRing.of_field _ _ fun z => by
    obtain ⟨p, q, e⟩ := (IntermediateField.mem_adjoin_range_iff ℚ x z).1 (top.ge trivial)
    exact ⟨Ideal.Quotient.mk _ p, Ideal.Quotient.mk _ q, by rw [am, am, e]⟩
  obtain ⟨u, u0, hu⟩ := 𝒞.specIdentity (MvPolynomial (elimInr_3 s N d) ℚ ⧸ RingHom.ker f) K (elimInrMonomial fun α => Ideal.Quotient.mk _ (X α))
    ((constantCoeffEqAdd s N _ 0).2.2.2.2.1 d _).1
  obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective u
  refine ⟨u, fun z => u0 (Ideal.Quotient.eq_zero_iff_mem.2 z), fun F _ zeroLocusGt y h ne p => valuationIdentity_7 ?_⟩
  have r := hu F (Ideal.Quotient.lift _ (aeval y : MvPolynomial (elimInr_3 s N d) ℚ →ₐ[ℚ] F).toRingHom fun P m => h P m) ne zeroLocusGt (by
    rw [memSupportIffCoeffSum]
    exact (congrArg (fun t => 𝒞.P F (elimInrMonomial t)) (funext fun α => aeval_X (R := ℚ) y α)).mpr p)
  rw [memSupportIffCoeffSum] at r
  exact (congrArg (fun t => 𝒞.P K (elimInrMonomial t)) (funext fun α => (am _).trans (aeval_X x α))).mp r

theorem elim (constantCoeffEqAdd : AevalCondition_4) (eeImpl : SmoothHypersurfacesCondition) (s N c d : ℕ) : ∃ (q : ℕ) (ψ : Fin q → MvPolynomial (elimInr_3 s N d) ℚ),
    ∀ (F : Type) [Field F] [CharZero F] (O : ValuationSubring F) (y : elimInr_3 s N d → F),
      (MvPolynomialSubtypeCondition c d O (elimInrMonomial y) ↔ (∀ i, y i ∈ O) ∧ ∃ l, O.valuation (aeval y (ψ l)) = 1) := by
  obtain ⟨e⟩ := eeImpl s N c d
  refine ⟨e.t, fun l => mvPolynomialElimInr_2 (elimInrMonomial (X : elimInr_3 s N d → MvPolynomial (elimInr_3 s N d) ℚ)) (e.φ l), fun F _ _ O y => ?_⟩
  obtain ⟨m1, prodEqMul⟩ := (constantCoeffEqAdd s N F 0).2.2.2.2.1 d y
  have c1 : (∀ α, (elimInrMonomial y).coeff α ∈ O) ↔ ∀ i, y i ∈ O := by
    refine ⟨fun h α => ?_, fun h β => ?_⟩
    · rw [← prodEqMul α]
      exact h _
    · by_cases m : β ∈ elimInr_3 s N d
      · have e := prodEqMul ⟨β, m⟩
        rw [show (elimInrMonomial y).coeff β = y ⟨β, m⟩ from e]
        exact h _
      · rw [notMem_support_iff.1 fun z => m (m1 z)]
        exact O.zero_mem
  have ev : ∀ l, mvPolynomialElimInr_2 (elimInrMonomial y) (e.φ l) = aeval y (mvPolynomialElimInr_2 (elimInrMonomial (X : elimInr_3 s N d → MvPolynomial (elimInr_3 s N d) ℚ)) (e.φ l)) := fun l => by
    obtain ⟨f, hf⟩ : ∃ f : MvPolynomial (elimInr_3 s N d) ℚ →+* F, ∀ P, aeval y P = f P :=
      ⟨(aeval y : MvPolynomial (elimInr_3 s N d) ℚ →ₐ[ℚ] F).toRingHom, fun _ => rfl⟩
    have h := ((constantCoeffEqAdd s N _ (elimInrMonomial (X : elimInr_3 s N d → MvPolynomial (elimInr_3 s N d) ℚ))).2.2.2.2.2.1 F f).2.2.2.1 (e.φ l)
    have e' : (fun α => f (X α)) = y := funext fun α => (hf _).symm.trans (aeval_X y α)
    rw [memSupportIffCoeffSum, e'] at h
    rw [h, hf]
  rw [e.good F O (elimInrMonomial y) m1, c1]
  exact and_congr_right fun _ => exists_congr fun l => by rw [ev]

end LieMatrixCondition
open LieMatrixCondition SmoothHypersurfaces.matrixCondition_9

theorem valuationIdentityNumberFieldMap : InrGtFlowData → SmoothHypersurfacesCondition → MvPolynomialIsHomogeneousCondition_6 → SmoothHypersurfaces.CharZeroMvPolynomialCondition_9 → SmoothHypersurfaces.NumberFieldExpCondition → CharZeroAlgebraicClosureCondition → NumberFieldCharZeroCondition_7 → MatrixMvPolynomialMatrixZeroLocus := by
  intro cardFactorial eeImpl fb baseSuppIdentity sh sp st s N n d a b c₀ θ 𝒞 toSubmoduleInProof_2 r
  have constantCoeffEqAdd := cardFactorial.aevalInProof
  have one_le : ∀ (F : Type) [Field F] [NumberField F], (1 : ℝ) ≤ |(discr F : ℝ)| := fun F _ _ => by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  obtain ⟨q, ψ, valuationLtOne⟩ := elim constantCoeffEqAdd eeImpl s N (N - (n + 1)) d
  have fderivEqAdd : ∀ {F : Type} [Field F] {a : F}, a ≠ 0 → (⊤ : ValuationSubring F).valuation a = 1 := fun h => valuationIff_5.2 ⟨h, trivial, trivial⟩
  obtain ⟨c, hc⟩ := st (elimInr_3 s N d) (fun c F _ _ y => Module.finrank ℚ F = r → ∀ M : ℕ, 0 < M → 𝒞.P F (elimInrMonomial y) →
    (∀ O : ValuationSubring F, O.valuation (M : F) = 1 → MvPolynomialSubtypeCondition (N - (n + 1)) d O (elimInrMonomial y)) → NumberFieldFinrankCondition_81 c M (elimInrMonomial y))
    (fun c c' le F _ _ y h hr M M0 p go => by
      obtain ⟨L, _, _, _, γ, l, z⟩ := h hr M M0 p go
      have t : (1 : ℝ) ≤ M * |(discr F : ℝ)| := one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.2 M0) (one_le F)
      exact ⟨L, _, ‹_›, _, γ, l.trans le, fun α => finsuppAntidiagIffDegree (mul_le_mul (Nat.cast_le.2 le) (pow_le_pow_right₀ t le)
        (pow_nonneg (zero_le_one.trans t) _) c'.cast_nonneg) (z α)⟩) (by
    intro K _ _ x top
    by_cases pxImpl : 𝒞.P K (elimInrMonomial x)
    swap
    · obtain ⟨u, u0, h⟩ := existsMvPolynomialAeval constantCoeffEqAdd 𝒞 x top pxImpl
      exact ⟨u, 0, u0, fun F _ _ y k ne _ _ _ p => absurd p (h F y k ne)⟩
    by_cases z : ∃ l, aeval x (ψ l) ≠ 0
    swap
    · refine ⟨1, 0, by simp, fun F _ _ y h _ _ M M0 _ go => ?_⟩
      obtain ⟨l, u⟩ := ((valuationLtOne F ⊤ y).1 (go ⊤ (fderivEqAdd (Nat.cast_ne_zero.2 M0.ne')))).2
      exact (z ⟨l, mt (h _) (valuationIff_5.1 u).1⟩).elim
    have tt : ∀ O : ValuationSubring K, Over ℚ O → ((∃ T ∈ (fun l => insert (aeval x (ψ l))⁻¹ (Set.range x)) '' {l | aeval x (ψ l) ≠ 0}, T ⊆ O) ↔
        (∀ i, x i ∈ O) ∧ ∃ l, O.valuation (aeval x (ψ l)) = 1) := fun O o => by
      simp only [Set.exists_mem_image, Set.insert_subset_iff, Set.range_subset_iff, valuationIff_5]
      exact ⟨fun ⟨l, a, b, c⟩ => ⟨c, l, a, zModIff o c _, b⟩, fun ⟨c, l, a, _, b⟩ => ⟨l, a, b, c⟩⟩
    obtain ⟨p, m, τ, f, g, ind, pairIdentity, al, fr⟩ := fb s N n d a b c₀ θ 𝒞 toSubmoduleInProof_2 ℚ K (elimInrMonomial x) _ pxImpl ((Set.toFinite _).image _) fun T u O o v => ⟨elimInrMonomial x, 1,
      (valuationLtOne K O x).2 ((tt O o).1 ⟨T, u, v⟩), (constantCoeffEqAdd s N _ _).1.symm⟩
    obtain ⟨u₀, w, u0, hw, h1⟩ := baseSuppIdentity K _ q p m x ψ τ f top z ind pairIdentity fun O o => by
      simpa only [tt O o] using fr O o
    choose Q hQ using fun α => den (k := ℚ) (al α)
    obtain ⟨u, u1, h2⟩ := sp s N d p K x τ g Q u₀ w top hw hQ
    obtain ⟨a', h1⟩ := h1 r
    obtain ⟨b', h2⟩ := h2 r
    obtain ⟨c, hToBlocks, h3⟩ := ackBound a' one_pos b'
    refine ⟨u * u₀, c, by rw [map_mul]; exact mul_ne_zero u1 u0, fun F _ _ y h ne hr M M0 _ go => ?_⟩
    obtain ⟨H, H1, l1, l2Impl⟩ := h3 M |(discr F : ℝ)| M0 (one_le F)
    rw [Nat.mul_one] at l1
    obtain ⟨L, _, _, _, g', rk, z'⟩ := h2 F y H hr H1 h ne fun j => finsuppAntidiagIffDegree (l1 _ (h1 F y M hr M0 h
      (right_ne_zero_of_mul (map_mul (aeval y) u u₀ ▸ ne)) (fun O v => (valuationLtOne F O y).1 (go O v)) j)) (sh F _).1
    exact ⟨L, _, ‹_›, _, g', rk.trans hToBlocks, fun α => finsuppAntidiagIffDegree l2Impl (z' α)⟩)
  refine ⟨c, fun K _ _ hr M F M0 p go => ?_⟩
  obtain ⟨y, rfl⟩ : ∃ y : elimInr_3 s N d → K, elimInrMonomial y = F := ⟨_, ((constantCoeffEqAdd s N K F).2.2.2.1 d (𝒞.basic K F p).1).2.2.2⟩
  exact hc K y hr M M0 p go
end ProjectiveVarieties
