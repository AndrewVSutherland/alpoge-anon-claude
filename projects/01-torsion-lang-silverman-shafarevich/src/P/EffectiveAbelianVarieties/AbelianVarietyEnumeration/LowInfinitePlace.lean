import P.EffectiveAbelianVarieties.AbelianVarietyEnumeration.IffPrimeOut
import P.EffectiveAbelianVarieties.ComputableAlgebraicNumbers.IsAdmissible
import P.EffectiveAbelianVarieties.AlgebraicNumberEmbeddings.InlInrDet

namespace ExplicitAbelianVarieties

open AlgebraicNumberSetting AllData ComplexTori.T ThetaCharacteristics.K ChartsAndUniformization subgroupInProof_3 Matrix ThetaConstants ThetaConstants.repEqZero

theorem normDistinct {I : Type} {p : ℕ} [Fact p.Prime] (ι : AlgebraicNumbers →+* PadicAlgCl p) {e : AlgebraicNumbers →+* ℂ} {c c' : ℂ}
    {y y' : I → AlgebraicNumbers} (z : c ≠ 0) (h : ∀ a, c * e (y a) = c' * e (y' a)) {b} (k : y b ≠ 0 ∧ ∀ a, ‖ι (y a)‖ ≤ ‖ι (y b)‖) :
    y' b ≠ 0 ∧ ∀ a, ‖ι (y' a)‖ ≤ ‖ι (y' b)‖ := by
  refine ⟨fun o => k.1 (by simpa [o, z] using h b), fun a => ?_⟩
  have : y b * y' a = y a * y' b := e.injective (mul_left_cancel₀ z (by
    rw [map_mul, map_mul, ← mul_assoc, ← mul_assoc, h, h]
    ring))
  refine le_of_mul_le_mul_left ?_ (norm_pos_iff.2 ((map_ne_zero ι).2 k.1))
  rw [← norm_mul, ← map_mul, this, map_mul, norm_mul]
  exact mul_le_mul_of_nonneg_right (k.2 a) (norm_nonneg _)

theorem subNeNorm {n g : ℕ} {y : toLexInProof (Fin g) 8 → AlgebraicNumbers} : ToLexCondition_2 n y ↔ ∀ (p : ℕ) [Fact p.Prime]
    (ι : AlgebraicNumbers →+* PadicAlgCl p), n < p → ∀ b : toLexInProof (Fin g) 8, ∃ b', (∃ l, 4 • (mvPolynomialEqAeval b' - mvPolynomialEqAeval b) = weierstrassPIdentity l) ∧ y b' ≠ 0 ∧
      ∀ a, ‖ι (y a)‖ ≤ ‖ι (y b')‖ := by
  have one (u v : ℕ) (t : ℤ) : (u : ℤ) = v + 2 • t ↔ 4 • ((u : ℝ) / (8 : ℕ) - v / (8 : ℕ)) = t := by
    rw [← Int.cast_inj (α := ℝ)]
    simp only [nsmul_eq_mul]
    push_cast
    exact ⟨fun h => by linarith, fun h => by linarith⟩
  have isOpenMemTarget (b b' : toLexInProof (Fin g) 8) (t) : SpanBoundArithmeticActionCondition.up b' = SpanBoundArithmeticActionCondition.up b + 2 • t ↔ 4 • (mvPolynomialEqAeval b' - mvPolynomialEqAeval b) = weierstrassPIdentity t := by
    simp only [Prod.ext_iff, funext_iff]
    exact and_congr (forall_congr' fun i => one _ _ _) (forall_congr' fun i => one _ _ _)
  refine ⟨fun h p _ ι lt b => ?_, fun h a b p _ ι lt => ?_⟩
  · obtain ⟨a, ha⟩ := Finite.exists_max fun a => ‖ι (y a)‖
    obtain ⟨_, ⟨c, ⟨t, q⟩, rfl⟩, z, le⟩ := h a b p ι lt
    exact ⟨c, ⟨t, (isOpenMemTarget b c t).1 q⟩, z, fun a' => (ha a').trans le⟩
  · obtain ⟨c, ⟨t, q⟩, z, le⟩ := h p ι lt b
    exact ⟨_, ⟨c, ⟨t, (isOpenMemTarget b c t).2 q⟩, rfl⟩, z, le a⟩

theorem lowInfinitePlace : NumberFieldAlgebraicNumbersCondition_4 := by
  rintro K _ A e g F Ω k n y n₂ k₀ ⟨s, N, N₀, low, up⟩ ⟨κ, infinitePlaceInProof, hy⟩
  rw [subNeNorm]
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
  refine ⟨fun h => ?_, fun h => ⟨F.dim_eq.le, fun w E lt γ ⟨E', f⟩ m R o => ?_⟩⟩
  · have key (p : ℕ) [Fact p.Prime] (ι : AlgebraicNumbers →+* PadicAlgCl p) (lt : n < p) :=
      (iffPrimeOut (ι := ι) b (by omega) (by decide) dvd_rfl).1 fun γ f m R o =>
        let E : RankMatrixCondition (PadicAlgClNormedFieldTheory.isPrimeIffEval (ι.comp (algebraMap K AlgebraicNumbers))) := ⟨p, ι, fun _ => Iff.rfl⟩
        h.2 _ ⟨p, ι, E.above⟩ lt γ ⟨⟨p, ι, E.above⟩, f⟩ m R fun d => o (Int.natCast_dvd_natCast.1 ((E.valuationIff_4 _).1 d))
    exact ⟨fun p _ ι lt c => ((key p ι lt).2 c).imp fun c' q => ⟨(isOpenMemTarget c c').1 q.1, normDistinct ι c₀
      (fun a => (value a).symm) q.2⟩, fun w E γ R lt f => (key E.p E.e lt).1 γ f R⟩
  let D : RankMatrixCondition w := ⟨E'.p, E'.e, E'.above⟩
  have eq : E'.p = E.p := (Nat.prime_dvd_prime_iff_eq E'.prime.out E.prime.out).1 (Int.natCast_dvd_natCast.1
    ((D.valuationIff_4 _).1 ((RankMatrixCondition.valuationIff_4 ⟨E.p, E.e, E.above⟩ _).2 dvd_rfl)))
  replace lt : n < E'.p := lt.trans_eq eq.symm
  exact (iffPrimeOut (ι := E'.e) b (by omega) (by decide) dvd_rfl).2 ⟨fun γ f R => h.2 w E' γ R lt f, fun c =>
    (h.1 _ E'.e lt c).imp fun c' q => ⟨(isOpenMemTarget c c').2 q.1, normDistinct _ infinitePlaceInProof value q.2⟩⟩ γ f m R
      fun d => o ((D.valuationIff_4 _).2 (Int.natCast_dvd_natCast.2 d))

end ExplicitAbelianVarieties
