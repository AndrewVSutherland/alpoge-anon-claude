import P.ArithmeticMiyaokaYau.FunctionDegrees.Small
noncomputable section
namespace Arithmetic.EffectiveFormImpl.DegreeOfDegreeOfCTheory
open MvPolynomial IntermediateField FunctionFieldCurves

theorem mvPolynomialNeZero_60 (c : ℂ) : (X 0 - MvPolynomial.C c : MvPolynomial (Fin 2) ℂ) ≠ 0 := by
  intro h
  have := congrArg (eval ![c + 1, 0]) h
  simp at this

theorem mvPolynomialEqZero_112 (c : ℂ) : (X 0 - MvPolynomial.C c : MvPolynomial (Fin 2) ℂ).degreeOf 1 = 0 := by
  apply Nat.eq_zero_of_le_zero
  refine (degreeOf_sub_le _ _ _).trans ?_
  simp [degreeOf_X, degreeOf_C]

theorem adjoinMembership_4 {K : Type} [Field K] [Algebra ℂ K] (u v : K) (j : Fin 2) :
    ![u, v] j ∈ adjoin ℂ (Set.range ![u, v]) := subset_adjoin ℂ _ (Set.mem_range_self j)

def intermediateFieldGt {K : Type} [Field K] [Algebra ℂ K] (u v : K) (hL : adjoin ℂ (Set.range ![u, v]) ≠ ⊥)
    (hc : IrreducibleSubmoduleCondition ℂ (adjoin ℂ (Set.range ![u, v]))) : FieldAlgTopParData where
  K := adjoin ℂ (Set.range ![u, v])
  aevalEqAlgebraMap := hc
  z j := ⟨![u, v] j, adjoinMembership_4 u v j⟩
  top := by
    rw [eq_top_iff]
    rintro x -
    have hx : (x : K) ∈ (adjoin ℂ (Set.range fun j : Fin 2 =>
        (⟨![u, v] j, adjoinMembership_4 u v j⟩ : adjoin ℂ (Set.range ![u, v])))).map (adjoin ℂ (Set.range ![u, v])).val := by
      rw [adjoin_map, ← Set.range_comp]
      exact x.2
    obtain ⟨s, hs, hsx⟩ := (mem_map _).1 hx
    rwa [← Subtype.ext hsx]

theorem totalDegreeAeval_2 {K : Type} [Field K] [Algebra ℂ K] (u v : K) (hL hc) (q : MvPolynomial (Fin 2) ℂ) :
    aeval (intermediateFieldGt u v hL hc).z q = 0 ↔ aeval ![u, v] q = 0 := by
  have h : (adjoin ℂ (Set.range ![u, v])).val (aeval (intermediateFieldGt u v hL hc).z q) = aeval ![u, v] q :=
    comp_aeval_apply _ _ q
  rw [← h]
  exact (map_eq_zero_iff _ (adjoin ℂ (Set.range ![u, v])).val.injective).symm

theorem finiteDimensionalEqFinrank_5 {K : Type} [Field K] [Algebra ℂ K] [IrreducibleSubmoduleCondition ℂ K] (hNatDegreeLeN : ArithmeticEffectiveFormCondition_2) {u : K}
    (hu : ∀ c : ℂ, u ≠ algebraMap ℂ K c) : FiniteDimensional ℂ⟮u⟯ K ∧ toNatInProof ℂ u = Module.finrank ℂ⟮u⟯ K := by
  obtain ⟨h1, h2⟩ := (hNatDegreeLeN ℂ K).rank u hu
  exact ⟨Module.finite_of_finrank_pos (h1 ▸ h2), h1⟩

theorem qNeAeval {K : Type} [Field K] [Algebra ℂ K] [IrreducibleSubmoduleCondition ℂ K] (hNatDegreeLeN : ArithmeticEffectiveFormCondition_2) (u v : K) :
    ∃ Q : MvPolynomial (Fin 2) ℂ, Q ≠ 0 ∧ aeval ![u, v] Q = 0 ∧ Q.degreeOf 1 ≤ toNatInProof ℂ u := by
  by_cases hu : ∀ c : ℂ, u ≠ algebraMap ℂ K c
  · obtain ⟨hf, he⟩ := finiteDimensionalEqFinrank_5 hNatDegreeLeN hu
    obtain ⟨Q, h0, h1, h2⟩ := small u v (transcendentalInProof_3 hu)
    exact ⟨Q, h0, h1, he ▸ h2⟩
  · push Not at hu
    obtain ⟨c, hc⟩ := hu
    refine ⟨X 0 - MvPolynomial.C c, mvPolynomialNeZero_60 c, by simp [hc], ?_⟩
    rw [mvPolynomialEqZero_112]; exact Nat.zero_le _

theorem irreducibleLeDegreeOf (hC : CardInjectiveSupportMonomialPrimes) (hNatDegreeLeN : ArithmeticEffectiveFormCondition_2) (hP : MvPolynomialDegreeOfCoeffParData) {K : Type} [Field K] [Algebra ℂ K]
    [IrreducibleSubmoduleCondition ℂ K] (u v : K) (hnc : (∀ c : ℂ, u ≠ algebraMap ℂ K c) ∨ ∀ c : ℂ, v ≠ algebraMap ℂ K c) :
    ∃ G : MvPolynomial (Fin 2) ℂ, Irreducible G ∧ (∀ q, aeval ![u, v] q = 0 ↔ G ∣ q) ∧
      G.degreeOf 1 ≤ toNatInProof ℂ u ∧ G.degreeOf 0 ≤ toNatInProof ℂ v := by
  set L := adjoin ℂ (Set.range ![u, v])
  have hL : L ≠ ⊥ := by
    intro h
    rcases hnc with hu | hvImpl
    · have : u ∈ L := subset_adjoin _ _ ⟨0, rfl⟩
      rw [h] at this
      obtain ⟨c, hc⟩ := mem_bot.1 this
      exact hu c hc.symm
    · have : v ∈ L := subset_adjoin _ _ ⟨1, rfl⟩
      rw [h] at this
      obtain ⟨c, hc⟩ := mem_bot.1 this
      exact hvImpl c hc.symm
  obtain ⟨hLc, -⟩ := hC.ratFunc_19 ℂ K L hL
  let C := intermediateFieldGt u v hL hLc
  obtain ⟨Q, hAevalGtElim, hQ, hNatDegreeLeN_2⟩ := qNeAeval hNatDegreeLeN u v
  obtain ⟨Q', hPolynomialIdentity_5, hQ', hPullEqBy_2⟩ := qNeAeval hNatDegreeLeN v u
  obtain ⟨G, hG, hGLeLam, hG0Impl⟩ := hP.vanishingIdealEqIdeal C Q hAevalGtElim ((totalDegreeAeval_2 u v hL hLc Q).2 hQ)
  have hkerImpl : ∀ q, aeval ![u, v] q = 0 ↔ G ∣ q := by
    intro q
    constructor
    · intro hq
      have hq' := (totalDegreeAeval_2 u v hL hLc q).2 hq
      have hvImpl : ∀ a, eval a G = 0 → eval a q = 0 := fun a ha =>
        (hP.null C q).1 hq' a ((hP.on C G hG hG0Impl a).2 ha)
      have hpr : (Ideal.span {G}).IsPrime := (Ideal.span_singleton_prime hG.ne_zero).2 hG.prime
      have hm : q ∈ vanishingIdeal ℂ (zeroLocus ℂ (Ideal.span {G})) := by
        rw [mem_vanishingIdeal_iff]
        intro a ha
        rw [mem_zeroLocus_iff] at ha
        exact hvImpl a (ha G (Ideal.subset_span rfl))
      rw [vanishingIdeal_zeroLocus_eq_radical, hpr.radical] at hm
      exact Ideal.mem_span_singleton.1 hm
    · rintro ⟨r, rfl⟩
      rw [map_mul, (totalDegreeAeval_2 u v hL hLc G).1 hG0Impl, zero_mul]
  refine ⟨G, hG, hkerImpl, ?_, ?_⟩
  · exact (degreeOfBound ((hkerImpl Q).1 hQ) hAevalGtElim 1).trans hNatDegreeLeN_2
  · have hr : aeval ![u, v] (rename equivPerm Q') = 0 := by rw [aevalIdentity_109]; exact hQ'
    have hr0 : rename equivPerm Q' ≠ 0 := fun h =>
      hPolynomialIdentity_5 (rename_injective _ (Equiv.injective equivPerm) (by rw [h, map_zero]))
    have hd := degreeOf_rename_of_injective (Equiv.injective equivPerm) (p := Q') 1
    rw [show equivPerm 1 = 0 from rfl] at hd
    refine (degreeOfBound ((hkerImpl _).1 hr) hr0 0).trans        ?_
    rw [hd]; exact hPullEqBy_2

end Arithmetic.EffectiveFormImpl.DegreeOfDegreeOfCTheory
