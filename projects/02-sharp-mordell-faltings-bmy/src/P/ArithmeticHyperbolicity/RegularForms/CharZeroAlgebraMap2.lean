import P.ArithmeticHyperbolicity.RegularForms.BirationalData

noncomputable section

namespace Arithmetic.RegularForms

open Arithmetic.GeneralTypeModels

namespace charZeroAlgebraMap_3

open Arithmetic.V.SchemeSetting

variable {L K : Type} [Field L] [Field K] [Algebra L K]

theorem isRegularOn_2 {p m : ℕ} {S T : Set K} (h : S ⊆ T) {ω : PluriForm L K p m}
    (hω : IsRegularOn L p m S ω) : IsRegularOn L p m T ω := by
  obtain ⟨t, c, z, hc, hz, rfl⟩ := hω
  exact ⟨t, c, z, fun a => h (hc a), fun a e i => h (hz a e i), rfl⟩

theorem spanIdentityMulSmulEq (m p : ℕ) (a f : K) (τ : Fin p → K) :
    aevalNeIdeal m (a • wedgeD L p τ) f = existsSubalgebraAlgebraicIndependent L m τ (f * a ^ m) := by
  simp only [aevalNeIdeal, existsSubalgebraAlgebraicIndependent]
  have h := (PiTensorProduct.tprod K (s := fun _ : Fin m => ⋀[K]^p Ω[K⁄L])).map_smul_univ
    (fun _ => a) (fun _ => wedgeD L p τ)
  rw [h, smul_smul, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem addIdentity_283 (X : Model L K) (b : Fin (X.M + 1)) (q : PrimeSpectrum (X.chartImpl b)) :
    (X.chartImpl b : Set K) ⊆ X.localRingImpl b q := fun y hy =>
  ⟨1, (Ideal.ne_top_iff_one _).mp q.isPrime.ne_top, by simpa using hy⟩

theorem localRingInclusion_3 (X : Model L K) (b : Fin (X.M + 1)) {q q' : PrimeSpectrum (X.chartImpl b)}
    (hle : q.asIdeal ≤ q'.asIdeal) : X.localRingImpl b q' ⊆ X.localRingImpl b q := by
  rintro y ⟨s, hs, h⟩
  exact ⟨s, fun h' => hs (hle h'), h⟩

theorem localRingMembership_2 {n : ℕ} (X : Model L K) (b : Fin (X.M + 1)) (q : PrimeSpectrum (X.chartImpl b))
    (z : Fin n → K) (hz : isUnitGtElim (X.localRingImpl b q) z = idealMvPolynomial_11 X b q) (i : Fin n) :
    z i ∈ X.localRingImpl b q := by
  have hmem : z i ∈ isUnitGtElim (X.localRingImpl b q) z := by
    refine ⟨fun j => if j = i then 1 else 0, fun j => ?_, ?_⟩
    · dsimp only
      split_ifs
      · exact addIdentity_283 X b q (one_mem _)
      · exact addIdentity_283 X b q (zero_mem _)
    · simp
  rw [hz] at hmem
  obtain ⟨s, a, hs, -, h⟩ := hmem
  exact ⟨s, hs, h ▸ a.2⟩

theorem emptyInProof_9 {p m : ℕ} (X : Model L K) (O : ValuationSubring K)
    {ω : PluriForm L K p m} (hω : IsRegularOn L p m (O : Set K) ω) :
    (ModelCountSizeEqnData.empty X).RelIndexCondition O ω := by
  obtain ⟨t, c, z, hc, hz, rfl⟩ := hω
  set z' : Fin t → Fin m → Fin p → K := fun a e i =>
    if O.valuation (z a e i) = 1 then z a e i else z a e i + 1 with hSubmoduleMatrixIdentity_3
  have hz' : ∀ a e i, O.valuation (z' a e i) = 1 := by
    intro a e i
    simp only [hSubmoduleMatrixIdentity_3]
    split_ifs with h
    · exact h
    · have hle : O.valuation (z a e i) ≤ 1 := (O.valuation_le_one_iff _).mpr (hz a e i)
      have hlt : O.valuation (z a e i) < O.valuation (1 : K) := by
        rw [map_one]; exact lt_of_le_of_ne hle h
      rw [Valuation.map_add_eq_of_lt_right _ hlt, map_one]
  have hw : ∀ a e, wedgeD L p (z' a e) = wedgeD L p (z a e) := by
    intro a e
    simp only [wedgeD]
    congr 1
    funext i
    simp only [hSubmoduleMatrixIdentity_3]
    split_ifs
    · rfl
    · simp
  have hNeInProof : ∀ a, (∏ e, ∏ i, z' a e i) ≠ 0 := by
    intro a
    refine Finset.prod_ne_zero_iff.mpr fun e _ => Finset.prod_ne_zero_iff.mpr fun i _ => ?_
    intro h0
    have := hz' a e i
    rw [h0, map_zero] at this
    exact zero_ne_one this
  refine ⟨t, fun a => c a * ∏ e, ∏ i, z' a e i, z', fun _ _ _ => none, ?_, ?_, ?_⟩
  · intro a e i
    exact hz' a e i
  · intro a
    have h1 : O.valuation (c a) ≤ 1 := (O.valuation_le_one_iff _).mpr (hc a)
    simp only [Option.elim, pow_zero, Finset.prod_const_one]
    show O.valuation (c a * ∏ e, ∏ i, z' a e i) ^ 1 ≤ 1
    rw [pow_one, map_mul, map_prod]
    simp only [map_prod, hz', Finset.prod_const_one, mul_one]
    exact h1
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [mul_div_cancel_right₀ _ (hNeInProof a)]
    congr 2
    funext e
    exact (hw a e).symm

theorem isRegularOnLocalRing {n p m : ℕ} (X : Model L K) (b : Fin (X.M + 1))
    (q : PrimeSpectrum (X.chartImpl b)) (z : Fin n → K)
    (ι : Fin (ModelCountSizeEqnData.empty X).count → Option (Fin n))
    (ω : PluriForm L K p m) (sumBound : ValuationCondition_15 (ModelCountSizeEqnData.empty X) b q z ι)
    (ht : ElimCardCondition (ModelCountSizeEqnData.empty X) (X.localRingImpl b q) z ι ω) :
    IsRegularOn L p m (X.localRingImpl b q) ω := by
  obtain ⟨c, hc, rfl⟩ := ht
  have h1 : ∀ g : Fin (ModelCountSizeEqnData.empty X).count → K, ∏ j, g j = 1 :=
    fun g => Fin.prod_univ_zero g
  let e := Fintype.equivFin (Fin m → Fin p → Fin n)
  refine ⟨Fintype.card (Fin m → Fin p → Fin n), fun k => c (e.symm k),
    fun k f i => z (e.symm k f i), fun k => hc _,
    fun k f i => localRingMembership_2 X b q z sumBound.parameters _, ?_⟩
  refine (e.symm.sum_comp _).symm.trans ?_
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [h1, div_one]
  rfl

end charZeroAlgebraMap_3

theorem charZeroAlgebraMap_3 : ArithmeticCondition_561 := by
  intro hconvInProof hTr argumentInProof_39 primeSpectrum_4 ihxInProof_2 hCompInProof_9 hLog L K _ _ _ _ X hX
  have : CharZero L := (algebraMap L ℂ).charZero
  have hNeInProof : Nonempty (Arithmetic.V.SchemeSetting.Model L K) := ⟨X⟩
  obtain ⟨n, hn⟩ := hTr L K hNeInProof
  rw [(ihxInProof_2 L K hNeInProof).1]
  constructor
  · rintro hno ⟨p, m, ω, f, hp, hind, hreg⟩
    apply hno
    have differentiableOnEqExp : ∀ i (O : ValuationSubring K), (∀ a : L, algebraMap L K a ∈ O) →
        PiTensorProductTprodCondition O (aevalNeIdeal m ω (f i)) := by
      intro i O hO
      obtain ⟨b, q, -, hsub⟩ := argumentInProof_39 L K X O hO
      exact (hLog L K p m O _).1 (charZeroAlgebraMap_3.isRegularOn_2 hsub (hreg i b q))
    obtain ⟨a, rfl⟩ := hCompInProof_9 L K p m ω f hNeInProof hind differentiableOnEqExp
    refine ⟨p, m, fun i => f i.succ / f 0, fun i => f i * a ^ m, hp, ?_, ?_⟩
    · simpa only [charZeroAlgebraMap_3.spanIdentityMulSmulEq] using hind
    · intro i O hO
      obtain ⟨b, q, -, hsub⟩ := argumentInProof_39 L K X O hO
      rw [← charZeroAlgebraMap_3.spanIdentityMulSmulEq]
      exact charZeroAlgebraMap_3.isRegularOn_2 hsub (hreg i b q)
  · rintro hno ⟨p, m, τ, f, hp, hind, hreg⟩
    apply hno
    have hSLeUniv : (ModelCountSizeEqnData.empty X).IndependentRatiosValuationSubring m τ f :=
      ⟨hp, hind, fun i O hO => charZeroAlgebraMap_3.emptyInProof_9 X O (hreg i O hO)⟩
    have htf := (primeSpectrum_4 L K X (ModelCountSizeEqnData.empty X) n p m τ f (emptyInProof_3 hconvInProof hn hX)).2 hSLeUniv
    refine ⟨p, m, Arithmetic.V.SchemeSetting.wedgeD L p τ, f, hp, hind, fun i b q => ?_⟩
    obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal q.asIdeal q.isPrime.ne_top
    obtain ⟨z, ι, sumBound, ht⟩ := htf.2.2 i b ⟨M, hM.isPrime⟩ hM
    exact charZeroAlgebraMap_3.isRegularOn_2
      (charZeroAlgebraMap_3.localRingInclusion_3 X b (q' := ⟨M, hM.isPrime⟩) hle)
      (charZeroAlgebraMap_3.isRegularOnLocalRing X b _ z ι _ sumBound ht)

end Arithmetic.RegularForms
