import P.ArithmeticHyperbolicity.GeneralTypeModels.PrimeSpectrumOneLeMul
import P.ArithmeticHyperbolicity.GeneralTypeModels.BirationalData

noncomputable section

namespace Arithmetic.GeneralTypeModels

open Arithmetic.V.SchemeSetting

namespace hYUniv

open scoped ENNReal

variable {L K : Type} [Field L] [Field K] [Algebra L K]

theorem yMemLocalRing (X : Model L K) (b : Fin (X.M + 1)) (q : PrimeSpectrum (X.chartImpl b)) {y : K}
    (hy : y ∈ X.chartImpl b) : y ∈ X.localRingImpl b q :=
  ⟨1, Ideal.one_notMem q.asIdeal, by simpa using hy⟩

theorem hYUniv_2 {X Y Z : Model L K} (h1 : ArithmeticHeightTransferCondition X Y) (h2 : ArithmeticHeightTransferCondition Y Z) : ArithmeticHeightTransferCondition X Z := by
  intro b
  obtain ⟨b1Impl, hb1⟩ := h1 b
  obtain ⟨b0Impl, hb0Impl⟩ := h2 b1Impl
  exact ⟨b0Impl, hb0Impl.trans hb1⟩

def subalgebraInProof_209 (A : Subalgebra L K) (Q : Ideal A) [hQ : Q.IsPrime] : Subalgebra L K where
  carrier := {y | ∃ s : A, s ∉ Q ∧ (s : K) * y ∈ A}
  mul_mem' := by
    rintro y z ⟨s, hs, hsy⟩ ⟨t, ht, htzImpl⟩
    refine ⟨s * t, fun h => (hQ.mem_or_mem h).elim hs ht, ?_⟩
    have := A.mul_mem hsy htzImpl
    convert this using 1
    push_cast
    ring
  add_mem' := by
    rintro y z ⟨s, hs, hsy⟩ ⟨t, ht, htzImpl⟩
    refine ⟨s * t, fun h => (hQ.mem_or_mem h).elim hs ht, ?_⟩
    have := A.add_mem (A.mul_mem t.2 hsy) (A.mul_mem s.2 htzImpl)
    convert this using 1
    push_cast
    ring
  algebraMap_mem' r := ⟨1, Ideal.one_notMem Q, by simp⟩
  one_mem' := ⟨1, Ideal.one_notMem Q, by simp⟩
  zero_mem' := ⟨1, Ideal.one_notMem Q, by simp⟩

def toidealMvPowerSeries (A : Subalgebra L K) (O : ValuationSubring K) (hA : ∀ a ∈ A, a ∈ O) : A →+* O where
  toFun a := ⟨a, hA a a.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

theorem valuationEqOne_11 (O : ValuationSubring K) {z : K} (hz0Impl : z ≠ 0) (hz : z ∈ O)
    (hz' : z⁻¹ ∈ O) :
    O.valuation z = 1 := by
  have hu : IsUnit (⟨z, hz⟩ : O) :=
    isUnit_iff_exists_inv.2 ⟨⟨z⁻¹, hz'⟩, Subtype.ext (by simp [mul_inv_cancel₀ hz0Impl])⟩
  exact (O.valuation_eq_one_iff _).1 hu

theorem localRingMemCoe (hC : AlgebraMapCondition_3) (X X' : Model L K) (ecInProof_2 : ArithmeticHeightTransferCondition X' X) (O : ValuationSubring K)
    (hO : LocalRingCondition X O) : LocalRingCondition X' O := by
  obtain ⟨hNeInProof, b, q, setInProof_6⟩ := hO
  have hmem : ∀ y, y ∈ O ↔ y ∈ X.localRingImpl b q := fun y => by
    rw [← SetLike.mem_coe, setInProof_6]
  have hchart : ∀ y ∈ X.chartImpl b, y ∈ O := fun y hy => (hmem y).2 (yMemLocalRing X b q hy)
  have hL : ∀ a : L, algebraMap L K a ∈ O := fun a => hchart _ (Subalgebra.algebraMap_mem _ a)
  obtain ⟨b', q', -, hq'⟩ := hC L K X' O hL
  have hA : ∀ y ∈ X'.chartImpl b', y ∈ O := fun y hy => hq' (yMemLocalRing X' b' q' hy)
  obtain ⟨b0Impl, hb0Impl⟩ := ecInProof_2 b'
  let P : PrimeSpectrum (X'.chartImpl b') :=
    ⟨Ideal.comap (toidealMvPowerSeries _ O hA) (IsLocalRing.maximalIdeal O), inferInstance⟩
  have hP : ∀ a : X'.chartImpl b', a ∈ P.asIdeal ↔ O.valuation (a : K) < 1 := fun a =>
    O.valuation_lt_one_iff (toidealMvPowerSeries _ O hA a)
  have hPv : ∀ a : X'.chartImpl b', a ∉ P.asIdeal → O.valuation (a : K) = 1 := fun a ha =>
    le_antisymm (O.valuation_le_one (toidealMvPowerSeries _ O hA a)) (not_lt.1 fun h => ha ((hP a).2 h))
  let S := subalgebraInProof_209 (X'.chartImpl b') P.asIdeal
  have hSA : ∀ y ∈ X'.chartImpl b', y ∈ S := fun y hy =>
    ⟨1, Ideal.one_notMem _, by simpa using hy⟩
  have hToSubringIdentity : ∀ y ∈ S, O.valuation y = 1 → y⁻¹ ∈ S := by
    rintro y ⟨t, ht, intermediateFieldAdjoin_54⟩ hy
    refine ⟨⟨_, intermediateFieldAdjoin_54⟩, fun h => ?_, ?_⟩
    · have h1 := (hP _).1 h
      simp only [map_mul, hPv t ht, hy, one_mul, lt_self_iff_false] at h1
    · have hy0 : y ≠ 0 := fun h0 => by simp [h0] at hy
      simp [mul_assoc, mul_inv_cancel₀ hy0]
  have hx0 : ∀ i, X.x i ≠ 0 := X.x_ne
  have eqnsInProof_3 : X.chartImpl b ≤ S := by
    refine Algebra.adjoin_le ?_
    rintro _ ⟨i, rfl⟩
    have hi : X.x i / X.x b0Impl ∈ X'.chartImpl b' := hb0Impl (Algebra.subset_adjoin ⟨i, rfl⟩)
    have hbbImpl : X.x b / X.x b0Impl ∈ X'.chartImpl b' := hb0Impl (Algebra.subset_adjoin ⟨b, rfl⟩)
    have hvImpl : O.valuation (X.x b / X.x b0Impl) = 1 := by
      refine valuationEqOne_11 O (div_ne_zero (hx0 b) (hx0 b0Impl)) (hA _ hbbImpl) ?_
      rw [inv_div]
      exact hchart _ (Algebra.subset_adjoin ⟨b0Impl, rfl⟩)
    have key : X.x i / X.x b = X.x i / X.x b0Impl * (X.x b / X.x b0Impl)⁻¹ := by
      rw [inv_div, div_mul_div_comm, mul_comm (X.x b0Impl) (X.x b), mul_div_mul_right _ _ (hx0 b0Impl)]
    show X.x i / X.x b ∈ S
    rw [key]
    exact S.mul_mem (hSA _ hi) (hToSubringIdentity _ (hSA _ hbbImpl) hvImpl)
  refine ⟨hNeInProof, b', P, ?_⟩
  ext y
  constructor
  · intro hy
    obtain ⟨s, hs, hsy⟩ := (hmem y).1 hy
    have hs0 : (s : K) ≠ 0 := fun h => hs (by
      have : s = 0 := Subtype.ext h
      rw [this]
      exact q.asIdeal.zero_mem)
    have hOneNotMem : (s : K)⁻¹ ∈ O := (hmem _).2
      ⟨s, hs, by rw [mul_inv_cancel₀ hs0]; exact (X.chartImpl b).one_mem⟩
    have hsvImpl : O.valuation (s : K) = 1 := valuationEqOne_11 O hs0 (hchart _ s.2) hOneNotMem
    have : y = (s * y) * (s : K)⁻¹ := by field_simp
    rw [this]
    exact S.mul_mem (eqnsInProof_3 hsy) (hToSubringIdentity _ (eqnsInProof_3 s.2) hsvImpl)
  · rintro ⟨s, hs, hsy⟩
    have hsvImpl := hPv s hs
    have hs0 : (s : K) ≠ 0 := fun h => by simp [h] at hsvImpl
    have : y = ((s : K) * y) * (s : K)⁻¹ := by field_simp
    change y ∈ O
    rw [this]
    refine O.mul_mem _ _ (hA _ hsy) (O.mem_of_valuation_le_one _ ?_)
    rw [map_inv₀, hsvImpl, inv_one]

theorem leTransGcongr {E : Type} [Field E] [Algebra L E] (Y : Model L E)
    {μ μ' : ValuationSubring E → ℝ≥0∞} (h : ∀ D, μ' D ≤ μ D) {p : ℕ}
    (hB : AtTopDimCondition Y μ' p) :
    AtTopDimCondition Y μ p := by
  obtain ⟨m, ω, hind, hω⟩ := hB
  refine ⟨m, ω, hind, fun i D hD => ?_⟩
  obtain ⟨u, a, hu, ha, hreg⟩ := hω i D hD
  refine ⟨u, a, hu, le_trans ?_ ha, hreg⟩
  gcongr
  exact h D

theorem multBound_4 (X : Model L K) (Δ : ModelCountSizeEqnData X) (O : ValuationSubring K) :
    1 ≤ valuationLevel Δ O := by
  unfold valuationLevel
  exact le_sup_left

theorem unfoldLeIInfLe (X X' : Model L K) (E : IntermediateField L K)
    (μ μ' : ValuationSubring K → ℝ≥0∞) (hμ : ∀ O, μ' O ≤ μ O)
    (hX : ∀ O, LocalRingCondition X O → LocalRingCondition X' O) (D : ValuationSubring E) :
    arithmeticInProof_52 X' μ' E D ≤ arithmeticInProof_52 X μ E D := by
  unfold arithmeticInProof_52
  refine le_iInf fun O => le_iInf fun e => le_iInf fun h => ?_
  refine iInf_le_of_le O <| iInf_le_of_le e <| iInf_le_of_le ⟨hX O h.1, h.2⟩ ?_
  gcongr
  exact hμ O

theorem coeffDistinct {n : ℕ} (r : Fin (n + 1) → Fin (n + 1) → Prop) (hrefl : ∀ i, r i i)
    (coeffInProof_52 : ∀ i j, r i j ∨ r j i) (htrans : ∀ i j k, r i j → r j k → r i k) :
    ∃ c, ∀ i, r i c := by
  classical
  obtain ⟨c, -, hc⟩ := Finset.exists_max_image Finset.univ
    (fun c => (Finset.univ.filter fun i => r i c).card) Finset.univ_nonempty
  refine ⟨c, fun i => ?_⟩
  by_contra h
  have hci := (coeffInProof_52 i c).resolve_left h
  have hsub : (Finset.univ.filter fun j => r j c) ⊆ Finset.univ.filter fun j => r j i := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact htrans _ _ _ hj hci
  have hlt := Finset.card_lt_card ((Finset.ssubset_iff_of_subset hsub).2
    ⟨i, by simp [hrefl], by simpa using h⟩)
  exact absurd (hc i (Finset.mem_univ _)) (not_le.2 hlt)

end hYUniv

open hYUniv in
theorem hYUniv : ArithmeticCondition_459 := by
  intro hS hC hR L K _ _ _ _ X E hE
  classical
  obtain ⟨hSqrtBound_2, p, hp, htrImpl, hallImpl⟩ := hE
  refine ⟨hSqrtBound_2, p, hp, htrImpl, fun Y hY => ?_⟩
  obtain ⟨Y', hHYUniv, hY'⟩ := hR L K X (Finset.univ.image
    fun ijImpl : Fin (Y.M + 1) × Fin (Y.M + 1) => (Y.x ijImpl.1 : K) / (Y.x ijImpl.2 : K))
  obtain ⟨X', hOneNotMem_2, hOneNotMem_3⟩ := hS L K Y'
  have hx : ∀ i, (Y.x i : K) ≠ 0 := fun i h => Y.x_ne i (by simpa using h)
  have hmor : LocalRingCondition_3 X' Y := by
    intro b q
    obtain ⟨b', hb'⟩ := hOneNotMem_3 b
    obtain ⟨c, hc⟩ := coeffDistinct (fun i j => (Y.x i : K) / (Y.x j : K) ∈ Y'.chartImpl b')
      (fun i => by rw [div_self (hx i)]; exact (Y'.chartImpl b').one_mem)
      (fun i j => by
        have := hY' b' _ (Finset.mem_image.2 ⟨(i, j), Finset.mem_univ _, rfl⟩)
        rwa [inv_div] at this)
      (fun i j k hij hjk => by
        have := (Y'.chartImpl b').mul_mem hij hjk
        rwa [div_mul_div_comm, mul_comm (Y.x i : K), mul_div_mul_left _ _ (hx j)] at this)
    exact ⟨c, fun i => yMemLocalRing X' b q (hb' (by push_cast; exact hc i))⟩
  have hX : ∀ O, LocalRingCondition X O → LocalRingCondition X' O := fun O hO =>
    localRingMemCoe hC X X' (hYUniv_2 hOneNotMem_3 hHYUniv) O hO
  exact leTransGcongr Y (fun D => unfoldLeIInfLe X X' E _ _ (fun O => multBound_4 X _ O) hX D)
    (hallImpl X' Y hOneNotMem_2 hY hmor)

end Arithmetic.GeneralTypeModels
