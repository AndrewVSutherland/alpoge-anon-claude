module
public import P.FrobeniusLocalAnalysis.IntegralBasisDigits.BasisOneLeCardLeHouseData
public import P.GaloisPrimeEstimates.ResidueCoordinates.ExpIdentityIdentity
public import P.GaloisPrimeEstimates.ResidueCoordinates.ExpIdentityLeCard

@[expose] public section

noncomputable section
open scoped BigOperators
namespace ZeroFreeHalfPlane.Field
open ArithmeticProofFramework ResidueGeometry
open ArithmeticProofFramework.ResidueGeometry.AbsSubLeExpectEqSumDivCardTheory ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory

variable {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D]

private theorem mapSubSubSelfEq_3 {K : Type} [CommRing K] (ι : O →+* K) (b : Module.Basis D ℤ O) {q : ℕ}
    (hq : ((q : ℕ) : O) ∈ RingHom.ker ι) {t t' : O} (h : expIdentity_2 b q t = expIdentity_2 b q t') : ι t = ι t' := by
  have h1 : expIdentity_2 b q (t - t') = 0 := by
    have e := map_sub (expIdentity_38 b q) t t'
    simp only [expIdentityIdentity_2] at e
    rw [e, h, sub_self]
  rw [idealIff] at h1
  have h2 : t - t' ∈ RingHom.ker ι :=
    (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hq)) h1
  rw [RingHom.mem_ker, map_sub, sub_eq_zero] at h2
  exact h2

private theorem ringHomMembership_2 {K : Type} [CommRing K] {ι : O →+* K} {π : O} {s : ℕ}
    (hπ : Ideal.span {π, (s : O)} = RingHom.ker ι) : π ∈ RingHom.ker ι ∧ ((s : ℕ) : O) ∈ RingHom.ker ι := by
  rw [← hπ]
  exact ⟨Ideal.subset_span (by simp), Ideal.subset_span (by simp)⟩

private theorem ringHomMembership_5 {K : Type} [CommRing K] {ι : O →+* K} {s : ℕ} (hs : ((s : ℕ) : O) ∈ RingHom.ker ι)
    {N : ℕ} (hN : s ∣ N) : ((N : ℕ) : O) ∈ RingHom.ker ι := by
  obtain ⟨k, rfl⟩ := hN
  rw [Nat.cast_mul]
  exact Ideal.mul_mem_right _ _ hs

private theorem reprIdentityCastNatCastEq {K : Type} [CommRing K] (ι : O →+* K) (b : Module.Basis D ℤ O) {s : ℕ}
    (hs : ((s : ℕ) : O) ∈ RingHom.ker ι) {q q' : ℕ} {x : expIdentity D q} {l : expIdentity D q'}
    (hx : ∀ j, (((x j).val : ℕ) : ZMod s) = (((l j).val : ℕ) : ZMod s)) : ι (lieLeNorm b x) = ι (lieLeNorm b l) := by
  apply mapSubSubSelfEq_3 ι b hs
  funext j
  simp only [expIdentity_2, reprIdentity, Int.cast_natCast]
  exact hx j

private theorem expIdentityIdentity_29 {K : Type} [CommRing K] (ι : O →+* K) (b : Module.Basis D ℤ O) {q : ℕ} [NeZero q]
    (hq : ((q : ℕ) : O) ∈ RingHom.ker ι) (t : O) : ι (lieLeNorm b (expIdentity_2 b q t)) = ι t :=
  mapSubSubSelfEq_3 ι b hq (zModIdentity_2 b _)

private theorem addIdentity_908 {K : Type} [CommRing K] (ι : O →+* K) (b : Module.Basis D ℤ O) {q : ℕ} [NeZero q]
    (hq : ((q : ℕ) : O) ∈ RingHom.ker ι) (x : expIdentity D q) (t : O) : ι (lieLeNorm b (expIdentity_3 b x t)) = ι (lieLeNorm b x) + ι t := by
  rw [← map_add]
  apply mapSubSubSelfEq_3 ι b hq
  rw [zModIdentity_2, expIdentityIdentity, zModIdentity_2]
  rfl

def expIdentity_70 (b : Module.Basis D ℤ O) (π : O) (s N : ℕ) {N₁ ρ M : ℕ} (x : expIdentity D N₁) (r : expIdentity D ρ)
    (z : expIdentity D M) : expIdentity D N :=
  expIdentity_2 b N (lieLeNorm b (expIdentity_3 b x (π * lieLeNorm b r)) + (s : O) * lieLeNorm b z)

theorem expIdentityIdentity_5 {K : Type} [CommRing K] (ι : O →+* K) (b : Module.Basis D ℤ O) {π : O} {s N N₁ ρ M : ℕ}
    [NeZero N] [NeZero N₁] (hπ : Ideal.span {π, (s : O)} = RingHom.ker ι) (hNM : N = s * M) (hSDivisibility_2 : s ∣ N₁) {x : expIdentity D N₁}
    {l : expIdentity D N} (hx : ∀ j, (((x j).val : ℕ) : ZMod s) = (((l j).val : ℕ) : ZMod s)) (r : expIdentity D ρ)
    (z : expIdentity D M) : ι (lieLeNorm b (expIdentity_70 b π s N x r z)) = ι (lieLeNorm b l) := by
  obtain ⟨hValuationLtOne_4, hsk⟩ := ringHomMembership_2 hπ
  have integerInProof_15 := ringHomMembership_5 hsk (show s ∣ N from ⟨M, hNM⟩)
  have hBasis := ringHomMembership_5 hsk hSDivisibility_2
  unfold expIdentity_70
  rw [expIdentityIdentity_29 ι b integerInProof_15, map_add, map_mul, RingHom.mem_ker.mp hsk, zero_mul, add_zero,
    addIdentity_908 ι b hBasis, map_mul, RingHom.mem_ker.mp hValuationLtOne_4, zero_mul, add_zero]
  exact reprIdentityCastNatCastEq ι b hsk hx

theorem expIdentityGt_13 {K : Type} [CommRing K] (ι : O →+* K) (b : Module.Basis D ℤ O) {π : O}
    {s N N₁ ρ M : ℕ} [NeZero N] [NeZero N₁] [NeZero ρ] [NeZero M]
    (hπ : Ideal.span {π, (s : O)} = RingHom.ker ι) (hNM : N = s * M) (hSDivisibility_2 : s ∣ N₁) (hSStrictBound_2 : s ∣ ρ)
    {L : MixedSampleSpace → expIdentity D N} (hL : IsUniformLocal L) {X₁ : MixedSampleSpace → expIdentity D N₁}
    (hX : ∀ ω j, (((X₁ ω j).val : ℕ) : ZMod s) = (((L ω j).val : ℕ) : ZMod s))
    {R : MixedSampleSpace → expIdentity D ρ} {Z' : MixedSampleSpace → expIdentity D M} (hGt_15 : IsUniformLocal fun ω => (R ω, Z' ω)) {Δ : Type} {W : MixedSampleSpace → Δ}
    (hW : Loc W) (hi : Indep (fun ω => (R ω, Z' ω)) (fun ω => (W ω, L ω, X₁ ω)))
    (hIndepGt_3 : Indep (fun ω => ι (lieLeNorm b (L ω))) W) :
    IsUniformLocal (fun ω => expIdentity_70 b π s N (X₁ ω) (R ω) (Z' ω)) ∧
      Indep (fun ω => expIdentity_70 b π s N (X₁ ω) (R ω) (Z' ω)) W := by
  classical
  obtain ⟨hValuationLtOne_4, hsk⟩ := ringHomMembership_2 hπ
  have integerInProof_15 := ringHomMembership_5 hsk (show s ∣ N from ⟨M, hNM⟩)
  obtain ⟨K₀, hK₀⟩ := ReprSumSelfSubRightApplyTheory.expIdentityIdentity_15 ι b hπ hNM hSDivisibility_2 hSStrictBound_2 (D := D)
  have hK : ∀ (x : expIdentity D N₁) (c : expIdentity D N),
      (Finset.univ.filter fun e : expIdentity D ρ × expIdentity D M => expIdentity_70 b π s N x e.1 e.2 = c).card =
        if ι (lieLeNorm b c) = ι (lieLeNorm b x) then K₀ else 0 := fun x c => hK₀ x c
  have hX₁ : Loc X₁ := hi.2.1.comp (fun p : Δ × expIdentity D N × expIdentity D N₁ => p.2.2)
  have derivInProof_3 : ∀ ω, ι (lieLeNorm b (X₁ ω)) = ι (lieLeNorm b (L ω)) := fun ω => reprIdentityCastNatCastEq ι b hsk (hX ω)
  have key : ∀ (c : expIdentity D N) (w : Δ),
      eventProbability (fun ω => expIdentity_70 b π s N (X₁ ω) (R ω) (Z' ω) = c ∧ W ω = w) =
        (K₀ : ℝ) / Fintype.card (expIdentity D ρ × expIdentity D M) * eventProbability (fun ω => ι (lieLeNorm b (L ω)) = ι (lieLeNorm b c)) *
          eventProbability (fun ω => W ω = w) := by
    intro c w
    have e1 := sumIdentityLocGtGt hGt_15 hi (fun (mvPolynomialInProof_7 : Δ × expIdentity D N × expIdentity D N₁) (e : expIdentity D ρ × expIdentity D M) =>
      expIdentity_70 b π s N mvPolynomialInProof_7.2.2 e.1 e.2 = c ∧ mvPolynomialInProof_7.1 = w)
    simp only at e1
    rw [e1, Fintype.expect_eq_sum_div_card]
    have e2 : ∀ e : expIdentity D ρ × expIdentity D M, eventProbability (fun ω => expIdentity_70 b π s N (X₁ ω) e.1 e.2 = c ∧ W ω = w) =
        ∑ x : expIdentity D N₁, if expIdentity_70 b π s N x e.1 e.2 = c then eventProbability (fun ω => W ω = w ∧ X₁ ω = x) else 0 := by
      intro e
      have hA : Loc fun ω => expIdentity_70 b π s N (X₁ ω) e.1 e.2 = c ∧ W ω = w :=
        (hX₁.evalEqZero hW).comp (fun p => expIdentity_70 b π s N p.1 e.1 e.2 = c ∧ p.2 = w)
      rw [sumIdentity_43 hA hX₁ (s := Finset.univ) (fun _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun x _ => ?_
      split_ifs with hx
      · exact ExportDependsOnTheory.propextSubmoduleEq fun ω => ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨by rw [h.2]; exact hx, h.1⟩, h.2⟩⟩
      · exact valueEqZero_26 fun ω h => hx (by rw [← h.2]; exact h.1.1)
    simp_rw [e2]
    rw [Finset.sum_comm]
    have e3Impl : ∀ x : expIdentity D N₁, (∑ e : expIdentity D ρ × expIdentity D M,
        if expIdentity_70 b π s N x e.1 e.2 = c then eventProbability (fun ω => W ω = w ∧ X₁ ω = x) else 0) =
          if ι (lieLeNorm b c) = ι (lieLeNorm b x) then (K₀ : ℝ) * eventProbability (fun ω => W ω = w ∧ X₁ ω = x) else 0 := by
      intro x
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, hK x c]
      split_ifs <;> simp
    simp_rw [e3Impl]
    have hA' : Loc fun ω => ι (lieLeNorm b (L ω)) = ι (lieLeNorm b c) ∧ W ω = w :=
      (hL.1.evalEqZero hW).comp (fun p => ι (lieLeNorm b p.1) = ι (lieLeNorm b c) ∧ p.2 = w)
    have e4 : (∑ x : expIdentity D N₁, if ι (lieLeNorm b c) = ι (lieLeNorm b x) then (K₀ : ℝ) * eventProbability (fun ω => W ω = w ∧ X₁ ω = x)
        else 0) = K₀ * eventProbability (fun ω => ι (lieLeNorm b (L ω)) = ι (lieLeNorm b c) ∧ W ω = w) := by
      rw [sumIdentity_43 hA' hX₁ (s := Finset.univ) (fun _ => Finset.mem_univ _), Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      split_ifs with hx
      · congr 1
        refine ExportDependsOnTheory.propextSubmoduleEq fun ω => ⟨fun h => ⟨⟨?_, h.1⟩, h.2⟩, fun h => ⟨h.1.2, h.2⟩⟩
        rw [← derivInProof_3 ω, h.2]
        exact hx.symm
      · have h0 : eventProbability (fun ω => (ι (lieLeNorm b (L ω)) = ι (lieLeNorm b c) ∧ W ω = w) ∧ X₁ ω = x) = 0 :=
          valueEqZero_26 fun ω h => hx (by rw [← h.2, derivInProof_3 ω]; exact h.1.1.symm)
        rw [h0, mul_zero]
    rw [e4]
    have e5 := mulIdentity_206 hIndepGt_3 (fun k => k = ι (lieLeNorm b c)) w
    rw [e5]
    ring
  have hLoc : Loc fun ω => expIdentity_70 b π s N (X₁ ω) (R ω) (Z' ω) :=
    (hX₁.evalEqZero hGt_15.1).comp (fun p => expIdentity_70 b π s N p.1 p.2.1 p.2.2)
  obtain ⟨toSubringMembership, hsWImpl⟩ := separableEqEval hW
  have hsRange : ∀ c : expIdentity D N, eventProbability (fun ω => expIdentity_70 b π s N (X₁ ω) (R ω) (Z' ω) = c) =
      (K₀ : ℝ) / Fintype.card (expIdentity D ρ × expIdentity D M) * eventProbability (fun ω => ι (lieLeNorm b (L ω)) = ι (lieLeNorm b c)) := by
    intro c
    have hA : Loc fun ω => expIdentity_70 b π s N (X₁ ω) (R ω) (Z' ω) = c := hLoc.comp (fun d => d = c)
    rw [sumIdentity_43 hA hW hsWImpl]
    simp_rw [key]
    rw [← Finset.mul_sum, iccEqW hW hsWImpl, mul_one]
  have haddImpl : ∀ a a' : expIdentity D N, ι (lieLeNorm b (a + a')) = ι (lieLeNorm b a) + ι (lieLeNorm b a') := by
    intro a a'
    rw [← map_add]
    apply mapSubSubSelfEq_3 ι b integerInProof_15
    rw [zModIdentity_2, expIdentityIdentity, zModIdentity_2, zModIdentity_2]
  have h0 : ι (lieLeNorm b (0 : expIdentity D N)) = 0 := by
    have := haddImpl 0 0
    rw [add_zero] at this
    linear_combination -this
  have fib : ∀ c : expIdentity D N, (Finset.univ.filter fun l : expIdentity D N => ι (lieLeNorm b l) = ι (lieLeNorm b c)).card =
      (Finset.univ.filter fun l : expIdentity D N => ι (lieLeNorm b l) = ι (lieLeNorm b (0 : expIdentity D N))).card := by
    intro c
    refine Finset.card_bij' (fun l _ => l - c) (fun l _ => l + c) ?_ ?_ ?_ ?_
    · intro l hl
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
      have := haddImpl (l - c) c
      rw [sub_add_cancel] at this
      linear_combination hl - this - h0
    · intro l hl
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
      linear_combination haddImpl l c + hl + h0
    · intro l _
      exact sub_add_cancel l c
    · intro l _
      exact add_sub_cancel_right l c
  have hpr : ∀ c : expIdentity D N, eventProbability (fun ω => ι (lieLeNorm b (L ω)) = ι (lieLeNorm b c)) =
      eventProbability (fun ω => ι (lieLeNorm b (L ω)) = ι (lieLeNorm b (0 : expIdentity D N))) := by
    intro c
    have ha := filterIdentity_3 hL.1 (fun l => ι (lieLeNorm b l) = ι (lieLeNorm b c)) (s := Finset.univ) (fun _ => Finset.mem_univ _)
    have hb := filterIdentity_3 hL.1 (fun l => ι (lieLeNorm b l) = ι (lieLeNorm b (0 : expIdentity D N))) (s := Finset.univ)
      (fun _ => Finset.mem_univ _)
    rw [ha, hb]
    simp_rw [hL.2]
    rw [Finset.sum_const, Finset.sum_const, fib c]
  have hκ : ∀ c : expIdentity D N, eventProbability (fun ω => expIdentity_70 b π s N (X₁ ω) (R ω) (Z' ω) = c) =
      1 / Fintype.card (expIdentity D N) := by
    have hallImpl : ∀ c : expIdentity D N, eventProbability (fun ω => expIdentity_70 b π s N (X₁ ω) (R ω) (Z' ω) = c) =
        eventProbability (fun ω => expIdentity_70 b π s N (X₁ ω) (R ω) (Z' ω) = 0) := fun c => by rw [hsRange, hsRange, hpr c]
    have hsum := iccEqW hLoc (s := Finset.univ) (fun _ => Finset.mem_univ _)
    simp_rw [hallImpl] at hsum
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
    intro c
    rw [hallImpl c]
    have hpos : (0 : ℝ) < Fintype.card (expIdentity D N) := by exact_mod_cast Fintype.card_pos
    field_simp
    linarith
  refine ⟨⟨hLoc, hκ⟩, hLoc, hW, fun c w => ?_⟩
  rw [key, hsRange]

theorem expIdentityLeCard_9 (b : Module.Basis D ℤ O) (π : O) {s N N₁ ρ M : ℕ} [NeZero N] [NeZero N₁] [NeZero M]
    (hNM : N = s * M) (hSDivisibility_2 : s ∣ N₁) {X₁ : MixedSampleSpace → expIdentity D N₁} {R : MixedSampleSpace → expIdentity D ρ} {Z' : MixedSampleSpace → expIdentity D M}
    (hZImpl : IsUniformLocal Z') (hi : Indep Z' fun ω => (X₁ ω, R ω)) :
    eventProbability (fun ω => lieLeNorm b (expIdentity_70 b π s N (X₁ ω) (R ω) (Z' ω)) ≠
      lieLeNorm b (expIdentity_3 b (X₁ ω) (π * lieLeNorm b (R ω))) + (s : O) * lieLeNorm b (Z' ω)) ≤ Fintype.card D * (N₁ : ℝ) / N :=
  ReprSumSelfSubRightApplyTheory.expIdentityLeCard_14 b hNM hSDivisibility_2 hZImpl
    (indepInProof_2 hi fun ω ω' h => by obtain ⟨h1, h2⟩ := Prod.mk.inj h; rw [h1, h2])

end ZeroFreeHalfPlane.Field
