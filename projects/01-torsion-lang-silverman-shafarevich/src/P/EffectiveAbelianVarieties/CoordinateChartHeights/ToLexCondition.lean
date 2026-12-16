import P.EffectiveAbelianVarieties.AbelianVarietyEnumeration.LowInfinitePlace

namespace ExplicitAbelianVarieties

open AlgebraicNumberSetting AllData ComplexTori.T ThetaCharacteristics.K ChartsAndUniformization subgroupInProof_3 Matrix ThetaConstants ThetaConstants.repEqZero

def ToLexCondition_3 {p g : ℕ} [Fact p.Prime] (ι : AlgebraicNumbers →+* PadicAlgCl p) (y : toLexInProof (Fin g) 8 → AlgebraicNumbers) : Prop :=
  ∀ a b : toLexInProof (Fin g) 8, ∃ b' t, SpanBoundArithmeticActionCondition.up b' = SpanBoundArithmeticActionCondition.up b + 2 • t ∧ y b' ≠ 0 ∧ ‖ι (y a)‖ ≤ ‖ι (y b')‖

theorem normIff_12 {p g : ℕ} [Fact p.Prime] {ι : AlgebraicNumbers →+* PadicAlgCl p} {y : toLexInProof (Fin g) 8 → AlgebraicNumbers} : ToLexCondition_3 ι y ↔
    ∀ b : toLexInProof (Fin g) 8, ∃ b', (∃ l, 4 • (mvPolynomialEqAeval b' - mvPolynomialEqAeval b) = weierstrassPIdentity l) ∧ y b' ≠ 0 ∧ ∀ a, ‖ι (y a)‖ ≤ ‖ι (y b')‖ := by
  have one (u v : ℕ) (t : ℤ) : (u : ℤ) = v + 2 • t ↔ 4 • ((u : ℝ) / (8 : ℕ) - v / (8 : ℕ)) = t := by
    rw [← Int.cast_inj (α := ℝ)]
    simp only [nsmul_eq_mul]
    push_cast
    exact ⟨fun h => by linarith, fun h => by linarith⟩
  have isOpenMemTarget (b b' : toLexInProof (Fin g) 8) (t) : SpanBoundArithmeticActionCondition.up b' = SpanBoundArithmeticActionCondition.up b + 2 • t ↔ 4 • (mvPolynomialEqAeval b' - mvPolynomialEqAeval b) = weierstrassPIdentity t := by
    simp only [Prod.ext_iff, funext_iff]
    exact and_congr (forall_congr' fun i => one _ _ _) (forall_congr' fun i => one _ _ _)
  refine ⟨fun h b => ?_, fun h a b => ?_⟩
  · obtain ⟨a, ha⟩ := Finite.exists_max fun a => ‖ι (y a)‖
    obtain ⟨c, t, q, z, le⟩ := h a b
    exact ⟨c, ⟨t, (isOpenMemTarget b c t).1 q⟩, z, fun a' => (ha a').trans le⟩
  · obtain ⟨c, ⟨t, q⟩, z, le⟩ := h b
    exact ⟨c, t, (isOpenMemTarget b c t).2 q, z, le a⟩

theorem AlgebraicNumbersChartOpensComplex.abelianVarietyIff_2 {K : snocLast} [NumberField K] {A : GaloisIsCommMonObjOfIsProperOfTheory.OverSpecGrpGaloisData K} {e : AlgebraicNumbers →+* ℂ} {g k : ℕ}
    (F : AlgebraicNumbersChartOpensComplex A e g) {Ω} {y : toLexInProof (Fin g) 8 → AlgebraicNumbers} (k₀ : k ≠ 0) (cover : ValuationSubringRegularOnCondition F.exp.ker Ω k)
    (rep : IdealSpanCondition e y (intermediateFieldInProof_3 8 Ω)) {w : GaloisIsCommMonObjOfIsProperOfTheory.MatrixSubmoduleArithmeticAction K} (odd : ¬ GaloisIsCommMonObjOfIsProperOfTheory.Dv w 2) :
    GaloisIsCommMonObjOfIsProperOfTheory.MvPolynomialSubtypeCondition A w ↔ ∀ E : GaloisIsCommMonObjOfIsProperOfTheory.RankMatrixCondition w, ToLexCondition_3 E.e y ∧ ∀ s : GaloisIsCommMonObjOfIsProperOfTheory.DualCondition K, GaloisIsCommMonObjOfIsProperOfTheory.SubalgebraMatrixCondition E.e 1 s.1 →
      ∀ P : GaloisIsCommMonObjOfIsProperOfTheory.MatrixMvPolynomialMatrixZeroLocus A, 4 • P = 0 → s • P = P := by
  obtain ⟨s, N, N₀, low, up⟩ := cover
  obtain ⟨κ, infinitePlaceInProof, hy⟩ := rep
  simp only [normIff_12]
  obtain ⟨ε, hε⟩ := ThetaConstants.K.algebraicNumbersIdentity_2 e
  obtain ⟨P, hP⟩ := s.algebraMapEqAeval
  let j : V (Fin g) →+ EncArrTopEncData (comapIffValuation A) e := (F.exp.comp N.mulVecLin.toAddMonoidHom).comp P.toLinearEquiv.toAddMonoidHom
  have hj (a) : j a = F.exp (N *ᵥ mapsToIdentity Ω a) := by rw [← hP]; rfl
  obtain ⟨M, _, X, π, b, rfl, -⟩ := existsNumberField_3 (A := comapIffValuation A) (j := j) ⟨F.dim_eq, s, ⟨fun a z => by
      obtain ⟨l, q⟩ := low _ ((hj a).symm.trans z)
      exact addSubgroupIff.2 ⟨_, P.injective (by rw [hP]; exact q.symm.trans (inlEqFromCols _ l).symm)⟩, k, k₀, fun l hl => by
      obtain ⟨a, rfl⟩ := addSubgroupIff.1 hl
      rw [map_nsmul, hj]
      exact (F.exp.map_nsmul _ _).symm.trans (up _ ⟨Sum.elim a.1 a.2, (inlEqFromCols _ _).symm⟩)⟩,
    _, F.parameter, F.exp, N, ⟨F.parameterExp.1, F.parameterExp.2, F.parameterExp.3, F.parameterExp.4⟩, N₀, hj⟩ hε
  have point (c : toLexInProof (Fin g) 8) : existsEncArr (natDegreeEqEval c) = mvPolynomialEqAeval c := by ext <;> simp [mvPolynomialEqAeval, existsEncArr, natDegreeEqEval]
  have value (c) : κ * e (y c) = X.c * e (X.θ (natDegreeEqEval c)) := (congrFun hy c).symm.trans (point c ▸ X.minpolyIdentity.polynomialMvPolynomial (natDegreeEqEval c) :)
  have c₀ : X.c ≠ 0 := (algebraicNumbersNeZero X.minpolyIdentity 0).elim fun _ => left_ne_zero_of_mul
  have isOpenMemTarget (c c' : toLexInProof (Fin g) 8) : 4 • (natDegreeEqEval c' - natDegreeEqEval c) ∈ ChartsAndUniformization.submoduleInProof_19 _ ↔ ∃ l, 4 • (mvPolynomialEqAeval c' - mvPolynomialEqAeval c) = weierstrassPIdentity l := by
    rw [PadicAlgClRingAutTheory.submoduleIff_7, show existsEncArr (4 • (natDegreeEqEval c' - natDegreeEqEval c)) = 4 • (mvPolynomialEqAeval c' - mvPolynomialEqAeval c) by ext <;> simp [mvPolynomialEqAeval, existsEncArr, natDegreeEqEval]]
  have natDegreeBound (E : GaloisIsCommMonObjOfIsProperOfTheory.RankMatrixCondition w) (m : ℕ) : GaloisIsCommMonObjOfIsProperOfTheory.Dv w m ↔ E.p ∣ m :=
    (RankMatrixCondition.valuationIff_4 ⟨E.p, E.e, E.above⟩ _).trans Int.natCast_dvd_natCast
  have key (E : GaloisIsCommMonObjOfIsProperOfTheory.RankMatrixCondition w) := iffPrimeOut (ι := E.e) b (fun q => odd ((natDegreeBound E 2).2 q.dvd)) (r := 8)
    (by decide) dvd_rfl
  refine ⟨fun h E => ?_, fun h γ ⟨E, f⟩ m R o => (key E).2 ⟨(h E).2, fun c => ((h E).1 c).imp fun c' q =>
    ⟨(isOpenMemTarget c c').2 q.1, normDistinct _ infinitePlaceInProof value q.2⟩⟩ γ f m R fun d => o ((natDegreeBound E m).2 d)⟩
  obtain ⟨four, valuationDistinct_8⟩ := (key E).1 fun γ f m R o => h γ ⟨E, f⟩ m R fun d => o ((natDegreeBound E m).1 d)
  exact ⟨fun c => (valuationDistinct_8 c).imp fun c' q =>
    ⟨(isOpenMemTarget c c').1 q.1, normDistinct E.e c₀ (fun a => (value a).symm) q.2⟩, four⟩

end ExplicitAbelianVarieties
