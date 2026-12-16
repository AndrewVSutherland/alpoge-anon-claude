module
public import P.SerreUniformityBounds.PeriodLatticeEstimates.CorollariesCondition2

public section

namespace Corollaries.EllipticTranscendence.PeriodPairWeierstrassPTheory_2

open Matrix
open scoped Classical

variable {p : ℕ} [Fact p.Prime] {J : Matrix (Fin 2) (Fin 2) (ZMod p)}

private lemma traceFinTwoLinearCombinationEq (hJImpl : TraceZModCondition J) : J 1 1 = -J 0 0 := by
  have h := hJImpl.1
  rw [trace_fin_two] at h
  linear_combination h

private lemma valueNeZero_450 (hJImpl : TraceZModCondition J) : J 0 1 ≠ 0 := by
  intro h
  apply hJImpl.2 (J 0 0)
  rw [det_fin_two, h, traceFinTwoLinearCombinationEq hJImpl]
  ring

private lemma valueNeZero_381 (hJImpl : TraceZModCondition J) : J 1 0 ≠ 0 := by
  intro h
  apply hJImpl.2 (J 0 0)
  rw [det_fin_two, h, traceFinTwoLinearCombinationEq hJImpl]
  ring

private lemma matrixIdentity_127 (s t : ZMod p) (i j : Fin 2) :
    (s • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) + t • J) i j = s * (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) i j + t * J i j := by
  simp

private lemma commuteInProof_43 {g : Matrix (Fin 2) (Fin 2) (ZMod p)} (hg : g ∈ matrixZMod_20 J) : Commute J g := by
  obtain ⟨s, t, rfl⟩ := hg
  exact ((Commute.one_right J).smul_right s).add_right ((Commute.refl J).smul_right t)

private lemma commuteInProof_9 {g h : Matrix (Fin 2) (Fin 2) (ZMod p)} (hg : g ∈ matrixZMod_20 J)
    (hh : h ∈ matrixZMod_20 J) : Commute g h := by
  obtain ⟨s, t, rfl⟩ := hg
  exact ((Commute.one_left h).smul_left s).add_left ((commuteInProof_43 hh).smul_left t)

private lemma matrixNeZero_4 (hJImpl : TraceZModCondition J) {s t : ZMod p} (h : s • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) + t • J ≠ 0) :
    (s • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) + t • J).det ≠ 0 := by
  have h11Impl := traceFinTwoLinearCombinationEq hJImpl
  rw [det_fin_two]
  simp only [matrixIdentity_127, one_apply_eq, one_apply_ne (show (0 : Fin 2) ≠ 1 by decide),
    one_apply_ne (show (1 : Fin 2) ≠ 0 by decide), h11Impl]
  by_cases ht : t = 0
  · subst ht
    have hs : s ≠ 0 := by
      rintro rfl
      simp at h
    simpa using hs
  · intro hdetImpl
    apply hJImpl.2 (s / t)
    rw [det_fin_two, h11Impl]
    field_simp
    linear_combination hdetImpl

private lemma formNeZero (hJImpl : TraceZModCondition J) {v : Fin 2 → ZMod p} (hvImpl : v ≠ 0) :
    J 0 1 * v 0 ^ 2 - 2 * J 0 0 * v 0 * v 1 - J 1 0 * v 1 ^ 2 ≠ 0 := by
  intro hD
  by_cases h1 : v 1 = 0
  · apply hvImpl
    have h0 : v 0 = 0 := by
      rw [h1] at hD
      have h : J 0 1 * v 0 ^ 2 = 0 := by linear_combination hD
      exact (pow_eq_zero_iff two_ne_zero).mp ((mul_eq_zero.mp h).resolve_left (valueNeZero_450 hJImpl))
    ext i
    fin_cases i <;> simp [h0, h1]
  · apply hJImpl.2 ((J 0 1 * v 0 - J 0 0 * v 1) / v 1)
    rw [det_fin_two, traceFinTwoLinearCombinationEq hJImpl]
    field_simp
    linear_combination J 0 1 * hD

private lemma existsFinCasesVecMul (hJImpl : TraceZModCondition J) {v : Fin 2 → ZMod p} (hvImpl : v ≠ 0) :
    ∃ k ∈ matrixZMod_20 J, v ᵥ* k = zMod_55 p := by
  obtain ⟨D, hDe⟩ : ∃ D, D = J 0 1 * v 0 ^ 2 - 2 * J 0 0 * v 0 * v 1 - J 1 0 * v 1 ^ 2 := ⟨_, rfl⟩
  have hD : D ≠ 0 := hDe ▸ formNeZero hJImpl hvImpl
  refine ⟨((J 0 1 * v 0 - J 0 0 * v 1) / D) • 1 + (-v 1 / D) • J, ⟨_, _, rfl⟩, ?_⟩
  ext i
  fin_cases i <;> simp [zMod_55, vecMul, dotProduct, Fin.sum_univ_two, traceFinTwoLinearCombinationEq hJImpl] <;>
    field_simp <;> rw [hDe] <;> ring

private lemma isUnitInProof_100 (hJImpl : TraceZModCondition J) {v : Fin 2 → ZMod p} {k : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (hk : k ∈ matrixZMod_20 J) (zMod_270 : v ᵥ* k = zMod_55 p) : IsUnit k := by
  obtain ⟨s, t, rfl⟩ := hk
  rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  refine matrixNeZero_4 hJImpl fun h => ?_
  rw [h, vecMul_zero] at zMod_270
  have h0 := congrFun zMod_270 0
  simp [zMod_55] at h0

private noncomputable def matrixZMod_8 (J : Matrix (Fin 2) (Fin 2) (ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p) :=
  (J 0 1)⁻¹ • (J - J 0 0 • 1)

private lemma matrixZModEqSingle (hJImpl : TraceZModCondition J) : zMod_55 p ᵥ* matrixZMod_8 J = Pi.single 1 1 := by
  have h := valueNeZero_450 hJImpl
  ext i
  fin_cases i <;> simp [zMod_55, matrixZMod_8, vecMul, dotProduct, Fin.sum_univ_two, h]

private lemma commuteMatrixZMod {g : Matrix (Fin 2) (Fin 2) (ZMod p)} (hg : g ∈ matrixZMod_20 J) :
    Commute (matrixZMod_8 J) g :=
  ((commuteInProof_43 hg).sub_left ((Commute.one_left g).smul_left (J 0 0))).smul_left (J 0 1)⁻¹

private noncomputable def zMod_222 (J m : Matrix (Fin 2) (Fin 2) (ZMod p)) : Fin 2 → ZMod p :=
  m 1 - m 0 ᵥ* matrixZMod_8 J

private lemma mulEqSum_3 (m g : Matrix (Fin 2) (Fin 2) (ZMod p)) (i : Fin 2) : (m * g) i = m i ᵥ* g := rfl

private lemma addIdentity_640 (m a : Matrix (Fin 2) (Fin 2) (ZMod p)) (i : Fin 2) : (m + a) i = m i + a i := rfl

private lemma zModEqZero_24 (hJImpl : TraceZModCondition J) {a : Matrix (Fin 2) (Fin 2) (ZMod p)} (ha : a ∈ matrixZMod_20 J) :
    zMod_222 J a = 0 := by
  have h1 : a 1 = Pi.single 1 1 ᵥ* a := (single_one_vecMul 1 a).symm
  have h0 : a 0 = zMod_55 p ᵥ* a := (single_one_vecMul 0 a).symm
  rw [zMod_222, sub_eq_zero, h1, h0, ← matrixZModEqSingle hJImpl, vecMul_vecMul, vecMul_vecMul,
    (commuteMatrixZMod ha).eq]

private lemma zModIdentity_314 (hJImpl : TraceZModCondition J) (m : Matrix (Fin 2) (Fin 2) (ZMod p))
    {a : Matrix (Fin 2) (Fin 2) (ZMod p)} (ha : a ∈ matrixZMod_20 J) : zMod_222 J (m + a) = zMod_222 J m := by
  have h := zModEqZero_24 hJImpl ha
  rw [zMod_222, sub_eq_zero] at h
  rw [zMod_222, zMod_222, addIdentity_640, addIdentity_640, add_vecMul, h]
  abel

private lemma zModIdentity_303 (m : Matrix (Fin 2) (Fin 2) (ZMod p)) {g : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (hg : g ∈ matrixZMod_20 J) : zMod_222 J (m * g) = zMod_222 J m ᵥ* g := by
  rw [zMod_222, zMod_222, mulEqSum_3, mulEqSum_3, sub_vecMul, vecMul_vecMul, vecMul_vecMul,
    (commuteMatrixZMod hg).eq]

private lemma ncardEqPow (hJImpl : TraceZModCondition J) : (matrixZMod_20 J).ncard = p ^ 2 := by
  have hsetImpl : matrixZMod_20 J = Set.range fun st : ZMod p × ZMod p => st.1 • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) + st.2 • J := by
    ext a
    constructor
    · rintro ⟨s, t, rfl⟩
      exact ⟨(s, t), rfl⟩
    · rintro ⟨⟨s, t⟩, rfl⟩
      exact ⟨s, t, rfl⟩
  have hinj : Function.Injective fun st : ZMod p × ZMod p => st.1 • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) + st.2 • J := by
    rintro ⟨s, t⟩ ⟨s', t'⟩ h
    have h10Impl := congrFun (congrFun h 1) 0
    have h00Impl := congrFun (congrFun h 0) 0
    simp only [matrixIdentity_127, one_apply_eq, one_apply_ne (show (1 : Fin 2) ≠ 0 by decide)] at h10Impl h00Impl
    have ht : t = t' := by
      have h := valueNeZero_381 hJImpl
      simpa [h] using h10Impl
    subst ht
    simp only [Prod.mk.injEq, and_true]
    linear_combination h00Impl
  rw [hsetImpl, Set.ncard_range_of_injective hinj, Nat.card_prod, Nat.card_zmod, sq]

private lemma eraseIdentity_11 {f : (Fin 2 → ZMod p) → Fin 2 → ZMod p} (hf : Function.Injective f)
    (h0 : f 0 = 0) (u : Fin 2 → ZMod p) : (({u} : Finset _).erase 0).image f = ({f u} : Finset _).erase 0 := by
  by_cases hu : u = 0
  · subst hu
    simp [h0]
  · have hfu : f u ≠ 0 := fun h => hu (hf (h.trans h0.symm))
    rw [Finset.erase_eq_of_notMem (by simpa using Ne.symm hu),
      Finset.erase_eq_of_notMem (by simpa using Ne.symm hfu), Finset.image_singleton]

private def matrixZMod_41 (w : Fin 2 → ZMod p) : Matrix (Fin 2) (Fin 2) (ZMod p) := Matrix.of ![0, w]

private lemma zModEqW (w : Fin 2 → ZMod p) : zMod_222 J (matrixZMod_41 w) = w := by
  change w - 0 ᵥ* matrixZMod_8 J = w
  rw [zero_vecMul, sub_zero]

theorem zModHunit : PrimeMatrixCondition_16 := by
  intro p _ J _ hJImpl
  choose k hValueEqZero_15 hk using fun v : {v : Fin 2 → ZMod p // v ≠ 0} => existsFinCasesVecMul hJImpl v.2
  have hunit : ∀ v, IsUnit (k v) := fun v => isUnitInProof_100 hJImpl (hValueEqZero_15 v) (hk v)
  refine ⟨fun v m => ({zMod_222 J m ᵥ* k v} : Finset _).erase 0, fun w => matrixZMod_41 w.1,
    ncardEqPow hJImpl, fun v m => Finset.notMem_erase 0 _, fun v m a ha => by dsimp only; rw [zModIdentity_314 hJImpl m ha],
    fun v m g hg _ => ?_, fun v w w' hww' => ?_, fun v => ?_⟩
  · dsimp only
    rw [eraseIdentity_11 (vecMul_injective_of_isUnit ‹IsUnit g›) (zero_vecMul g), zModIdentity_303 m hg,
      vecMul_vecMul, vecMul_vecMul, (commuteInProof_9 hg (hValueEqZero_15 v)).eq]
  · refine Finset.disjoint_of_subset_left (Finset.erase_subset _ _)
      (Finset.disjoint_of_subset_right (Finset.erase_subset _ _) (Finset.disjoint_singleton.mpr ?_))
    rw [zModEqW, zModEqW]
    exact fun h => hww' (Subtype.ext (vecMul_injective_of_isUnit (hunit v) h))
  · dsimp only
    rw [zModEqW, hk v]
    refine Finset.erase_eq_of_notMem (Finset.notMem_singleton.mpr fun h => ?_)
    simpa [zMod_55] using (congrFun h 0).symm

end Corollaries.EllipticTranscendence.PeriodPairWeierstrassPTheory_2
