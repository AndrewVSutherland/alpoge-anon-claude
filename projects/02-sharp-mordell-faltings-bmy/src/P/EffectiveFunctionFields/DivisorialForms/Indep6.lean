import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply
import P.EffectiveFunctionFields.DivisorialForms.BoundedDegree
import P.EffectiveFunctionFields.DivisorialForms.DegreeOfLeE
import P.EffectiveFunctionFields.DivisorialForms.TraceMemAdjoin
import P.EffectiveFunctionFields.DivisorialForms.IntermediateFieldIdentity
import P.EffectiveFunctionFields.DivisorialForms.CutOutInWeight

noncomputable section

namespace Arithmetic.MilnorWood.TupleHeightInequality

open MvPolynomial Module Arithmetic.V Arithmetic.V.EffectiveForm
open MvPolynomial Module Arithmetic.V Arithmetic.V.EffectiveForm

namespace liftCondition_149

def indepInProof_4 {d : ℕ} (X : LocMeasureCondition d) : FieldCharZeroCharZeroQuotData where
  K := X.K
  τ := Fin X.n
  y := X.τ
  indep := X.basis.1

theorem algOfSize {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : AlgOfSize g y x) : AlgOfSize g' y x := by
  obtain ⟨H, hH, hb, he⟩ := hx
  exact ⟨H, hH, (boundedDegree_2 _ Unit g g' H H).1 h hb, he⟩

theorem addBound_6 {d : ℕ} (X : LocMeasureCondition d) : X.n ≤ d + 2 := by
  have hT : Function.Injective X.T := (X.basis.1.injective).of_comp
  simpa using Fintype.card_le_of_injective X.T hT

theorem famInProof_5 {d N : ℕ} (X : LocMeasureCondition d) {e : Fin N → X.K} {s s' : ℕ} (h : s ≤ s') (he : X.FamImpl s e) :
    X.FamImpl s' e :=
  ⟨he.1.trans h, fun i => algOfSize h (he.2 i)⟩

theorem aevalMemAdjoin {d : ℕ} (X : LocMeasureCondition d) (p : MvPolynomial (Fin (d + 2)) ℤ) :
    aeval X.y p ∈ Algebra.adjoin ℚ (Set.range X.y) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp => rw [map_mul, aeval_X]; exact mul_mem hp (Algebra.subset_adjoin ⟨i, rfl⟩)

theorem instFiniteDimensionalFractionRing {d : ℕ} (X : LocMeasureCondition d) :
    FiniteDimensional (IntermediateField.adjoin ℚ (Set.range X.y)) X.K := by
  have h1 : Module.finrank (IntermediateField.adjoin ℚ (Set.range X.y)) X.K = 1 :=
    by rw [show IntermediateField.adjoin ℚ (Set.range X.y) = ⊤ from X.top]
       exact IntermediateField.finrank_top
  exact Module.finite_of_finrank_pos (by rw [h1]; norm_num)

end liftCondition_149

theorem liftCondition_149 : LiftCondition_151 := by
  intro independentInProof_3 hPow G G' hGG' logHeightInProof_12 flatAlgebraMap botInProof_3 g d X hX
  have hG : ValuationCondition G := hGG'.1
  obtain ⟨-, toSInProof, -, -, quotInProof_4, -⟩ := logHeightInProof_12
  have hn : X.n ≤ d + 2 := liftCondition_149.addBound_6 X
  have torsionPoints : d + 2 ≤ g := hX.1
  obtain ⟨j0Impl, hj0⟩ : ∃ j0Impl, j0Impl = g * (X.n + 4) := ⟨_, rfl⟩
  obtain ⟨m0, hm0⟩ : ∃ m0, m0 = j0Impl + X.n + 4 := ⟨_, rfl⟩
  have hByIdentity_425 : g ≤ m0 := by
    have : g ≤ g * (X.n + 4) := Nat.le_mul_of_pos_right g (by omega)
    omega
  obtain ⟨pairIdentity, rEqZero, hPairIdentityInjective⟩ := independentInProof_3 ℚ X.K X.n d X.D X.y X.injective X.zero X.one
    (liftCondition_149.instFiniteDimensionalFractionRing X) (j0Impl + 1)
  have hform : ∀ a, X.IsFormImpl m0 (X.y a ^ (j0Impl + 1) * pairIdentity) := by
    intro a O hO
    obtain ⟨u, hu1, hu2⟩ := hPairIdentityInjective O hO.1
    refine ⟨u, fun hg => hu1 hg.2, ?_⟩
    have e : j0Impl + 1 + X.n + 3 = m0 := by omega
    have := hu2 a
    rw [e] at this
    exact this
  have hIsFormEqHform : X.IsFormImpl m0 pairIdentity := by simpa [X.one] using hform 1
  obtain ⟨N, e, hSubIdentity_3, hspanImpl⟩ := flatAlgebraMap m0 d m0 X (liftCondition_149.famInProof_5 X hByIdentity_425 hX) le_rfl
  have hPairIdentityEqHspan : pairIdentity ∈ isUnitGtElim e := hspanImpl _ hIsFormEqHform
  obtain ⟨t, ht⟩ : ∃ t, t = G m0 := ⟨_, rfl⟩
  have hAlgebraMapIdentity_109 : m0 ≤ t := ht ▸ (hG.valuationStrictBound_2 m0).le
  have hNt : N ≤ t := ht ▸ hSubIdentity_3.1
  have hLiftConditionIdentity_9 : (liftCondition_149.indepInProof_4 X).FamImpl t X.y :=
    ⟨by show Fintype.card (Fin X.n) ≤ t; simp; omega, by simp; omega,
      fun l => liftCondition_149.algOfSize (by omega) (hX.2 l)⟩
  have hq : ∀ i, QuotOfSize (G t) X.y (e i) := fun i =>
    quotInProof_4 (liftCondition_149.indepInProof_4 X) t (Fin (d + 2)) X.y (e i) hLiftConditionIdentity_9 (ht ▸ hSubIdentity_3.2 i)
      (by show e i ∈ (gen X.y : IntermediateField ℚ X.K); rw [X.top]; trivial)
  choose a b ha hb hb0Impl hab using hq
  obtain ⟨P, hP⟩ : ∃ P, P = N * G t := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L, L = P + 1 := ⟨_, rfl⟩
  obtain ⟨Δ, hPeriodPairIdentity_2⟩ : ∃ Δ : MvPolynomial (Fin (d + 2)) ℤ, Δ = ∏ i, b i := ⟨_, rfl⟩
  obtain ⟨hmono, -, eqnsInProof_3, hC, -, -, hmul, hpowImpl, -, hAevalIdentity_4, -, -, hspImpl, -⟩ :=
    boundedDegree_2 (Fin (d + 2)) (Fin N) 0 0 0 0
  have hΔ : Bounded P Δ := by
    have := ((boundedDegree_2 (Fin (d + 2)) (Fin N) (G t) 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1
      Finset.univ b (fun i _ => hb i)).2
    simpa [hPeriodPairIdentity_2, hP] using this
  have hTotalDegreeLePow_2 : Δ.totalDegree ≤ L := hΔ.1.trans (by omega)
  have hAevalDistinct_62 : aeval X.y Δ ≠ 0 := by
    rw [hPeriodPairIdentity_2, map_prod]; exact Finset.prod_ne_zero_iff.mpr fun i _ => hb0Impl i
  have hAevalEqBy_11 : ∀ x ∈ isUnitGtElim e, aeval X.y Δ * x ∈ Algebra.adjoin ℚ (Set.range X.y) := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      rw [hPeriodPairIdentity_2, map_prod, ← Finset.prod_erase_mul _ _ (Finset.mem_univ i), mul_assoc, hab i]
      exact Subalgebra.mul_mem _
        (Subalgebra.prod_mem _ fun k _ => liftCondition_149.aevalMemAdjoin X _)
        (liftCondition_149.aevalMemAdjoin X _)
    | zero => rw [mul_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
    | smul q x _ hx => rw [mul_smul_comm]; exact Subalgebra.smul_mem _ hx q
  obtain ⟨s2, hs2Impl⟩ : ∃ s2, s2 = L + m0 + (j0Impl + 1) + t := ⟨_, rfl⟩
  obtain ⟨bbImpl, hHGG_15, hDivNeZeroDistinct_3, hHGG_17, hHGG_23⟩ :=
    botInProof_3 s2 d L m0 (j0Impl + 1) N X e (liftCondition_149.famInProof_5 X (by omega) hX)
      (liftCondition_149.famInProof_5 X (by omega) (ht ▸ hSubIdentity_3)) (by omega) (by omega) pairIdentity hPairIdentityEqHspan rEqZero hform
  have hres := hPow d L m0 j0Impl X bbImpl Δ hHGG_23 hTotalDegreeLePow_2 (hAevalEqBy_11 bbImpl hHGG_15)
  obtain ⟨s3Impl, hEquivIdentity⟩ : ∃ s3Impl, s3Impl = G s2 + 2 * L := ⟨_, rfl⟩
  have hHGG_6 : s2 < G s2 := hG.valuationStrictBound_2 s2
  have hsize : AlgOfSize (G s3Impl) X.τ (bbImpl ^ L * aeval X.y Δ) := by
    let w : Option (Fin (d + 2)) → X.K := fun o => o.elim bbImpl X.y
    have hw : ∀ l, AlgOfSize s3Impl (liftCondition_149.indepInProof_4 X).y (w l) := by
      intro l
      cases l with
      | none => exact liftCondition_149.algOfSize (by omega) hHGG_17
      | some i => exact liftCondition_149.algOfSize (by omega) (hX.2 i)
    have hquot : QuotOfSize s3Impl w (bbImpl ^ L * aeval X.y Δ) := by
      refine ⟨MvPolynomial.X none ^ L * rename some Δ, 1, ?_, ?_, by simp, ?_⟩
      · have derivInProof_3 := boundedDegree_2 (Option (Fin (d + 2))) (Fin (d + 2)) 1 0 (MvPolynomial.X none) 0
        have h1 := derivInProof_3.2.2.2.2.2.2.2.1 (derivInProof_3.2.2.1 none) L
        have h2 := (boundedDegree_2 (Fin (d + 2)) (Option (Fin (d + 2))) P 0 Δ 0).2.2.2.2.2.2.2.2.2.1
          hΔ some
        have h3 := (boundedDegree_2 (Option (Fin (d + 2))) (Fin (d + 2)) (L * 1) P
          (MvPolynomial.X none ^ L) (rename some Δ)).2.2.2.2.2.2.1 h1 h2
        exact (boundedDegree_2 (Option (Fin (d + 2))) (Fin (d + 2)) (L * 1 + P) s3Impl _ 0).1
          (by omega) h3
      · have := (boundedDegree_2 (Option (Fin (d + 2))) (Fin (d + 2)) s3Impl 0 0 0).2.2.2.1 1
          (by simp; exact Nat.one_le_two_pow)
        simpa using this
      · simp [w, aeval_rename, Function.comp_def]
    exact (toSInProof (liftCondition_149.indepInProof_4 X) s3Impl (Option (Fin (d + 2)))).1 w _ hw hquot
  have h2g : g ≤ G^[2] g := hG.bLePow 2 g
  have hn2 : X.n ≤ G^[2] g := by omega
  have hc2Impl : 4 ≤ G^[2] g := le_trans (by norm_num) (hG.powBoundInProof_7 g)
  have hn3 : X.n + 4 ≤ G^[3] g := hG.add_memInProof hn2 hc2Impl
  have hAddEqMulLeMulRight_2 : j0Impl ≤ G^[4] g := hj0 ▸ hG.mulLeMax (hG.up h2g (by norm_num)) hn3
  have hDvdIdentity : m0 ≤ G^[5] g := by
    have : j0Impl + (X.n + 4) ≤ G^[5] g := hG.add_memInProof hAddEqMulLeMulRight_2 (hG.up hn3 (by norm_num))
    rw [hm0]; omega
  have hPowEqLeTrans_17 : t ≤ G^[6] g := ht ▸ hG.powBoundInProof_4 hDvdIdentity
  have hPowEqPowBound_35 : G t ≤ G^[7] g := hG.powBoundInProof_4 hPowEqLeTrans_17
  have hPowIdentity_52 : P ≤ G^[8] g := hP ▸ hG.mulLeMax (hG.up (hNt.trans hPowEqLeTrans_17) (by norm_num)) hPowEqPowBound_35
  have hPowEqOne_4 : 2 ≤ G^[8] g := le_trans (by norm_num) (hG.up (hG.powBoundInProof_7 g) (by norm_num))
  have frameInProof_13 : L ≤ G^[9] g := by
    have : P + 2 ≤ G^[9] g := hG.add_memInProof hPowIdentity_52 hPowEqOne_4
    omega
  have hs2' : s2 ≤ G^[12] g := by
    have h10Impl := hG.add_memInProof frameInProof_13 (hG.up hDvdIdentity (by norm_num))
    have h11Impl := hG.add_memInProof h10Impl (hG.up (show j0Impl + 1 ≤ G^[10] g by
      have : j0Impl + 2 ≤ G^[10] g :=
        hG.add_memInProof (hG.up hAddEqMulLeMulRight_2 (show 4 ≤ 9 by norm_num)) (hG.up hPowEqOne_4 (by norm_num))
      omega)
      (by norm_num))
    have h12 := hG.add_memInProof h11Impl (hG.up hPowEqLeTrans_17 (by norm_num))
    rw [hs2Impl]; exact h12
  have hPowEqCeilLtAddOne : s3Impl ≤ G^[14] g := by
    have h13 := hG.powBoundInProof_4 hs2'
    have h10Impl := hG.mulLeMax (hG.up hPowEqOne_4 (by norm_num)) frameInProof_13
    have := hG.add_memInProof h13 (hG.up h10Impl (by norm_num))
    rw [hEquivIdentity]; exact this
  have hHGGIdentity : G s3Impl ≤ G' g := hGG'.le (hG.powBoundInProof_4 hPowEqCeilLtAddOne) (by norm_num)
  have hmjImpl : m0 * L + j0Impl * L ≤ G' g := by
    have h1 := hG.mulLeMax (hG.up hDvdIdentity (by norm_num)) frameInProof_13
    have h2 := hG.mulLeMax (hG.up hAddEqMulLeMulRight_2 (by norm_num)) frameInProof_13
    exact hGG'.le (hG.add_memInProof h1 h2) (by norm_num)
  refine ⟨m0 * L, j0Impl * L, bbImpl ^ L * aeval X.y Δ, Nat.mul_pos (by omega) (by omega), hmjImpl, ?_,
    mul_ne_zero (pow_ne_zero _ hDivNeZeroDistinct_3) hAevalDistinct_62, liftCondition_149.algOfSize hHGGIdentity hsize, hres⟩
  apply le_of_eq
  rw [hm0, hj0]; ring

end Arithmetic.MilnorWood.TupleHeightInequality
