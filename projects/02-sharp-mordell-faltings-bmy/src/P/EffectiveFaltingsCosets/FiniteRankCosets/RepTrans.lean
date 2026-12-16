module
public import P.EffectiveFaltingsCosets.FiniteRankCosets.MvPolynomial
public import P.EffectiveFaltingsCosets.FiniteRankCosets.ExistsAlgebraicIndependentElim
public import P.EffectiveFaltingsCosets.FiniteRankCosets.AddSubgroupOfSub
public import P.EffectiveFaltingsCosets.FiniteRankCosets.EvalEqZero

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open MvPolynomial Arithmetic.V.EffectiveForm

namespace PointConditionCondition_4
variable {G : ℕ → ℕ}

abbrev repInProof_7 {K : Type} [Field K] [CharZero K] {τ : Type} [Fintype τ] (y : τ → K)
    (h : AlgebraicIndependent ℚ y) : FieldCharZeroCharZeroQuotData := ⟨K, τ, y, h⟩

theorem factorialEqAeval (hT : BallEtaleSizedIteratesData G) (hG : ValuationCondition G) {S : UltrafilterTendstoTendstoCharZero} {g : ℕ} {θ : S.k} (hA : S.PointSupportMatrixCondition_2 g θ)
    {p q : S.G.Point S.E} {x y : Fin (S.r + 1) → S.E} {b b' : Fin (S.r + 1)} (hp : p.SrcCompatAevalIffTgtData x) (hq : q.SrcCompatAevalIffTgtData y)
    (hxb : x b ≠ 0) (hyb : y b' ≠ 0) {d₀ : MvPolynomial (Fin (S.r + 1) ⊕ Fin (S.r + 1)) S.k}
    (hd₀ : d₀ ∈ mvPolynomialInProof_584 S) (ha : aeval (Sum.elim x y) d₀ ≠ 0) :
    ∃ P : MvPolynomial (applyNonneg S (mvPolynomialInProof_584 S)) ℤ, (((2 ^ G (G (G^[8] g))).factorial : ℕ) : S.E) =
      aeval (Sum.elim x y) d₀ * aeval (rangeEqTop S θ (mvPolynomialInProof_584 S) x y b b' (aeval (Sum.elim x y) d₀)) P := by
  classical
  obtain ⟨hS, hΛ, K₀, _, _, _, _, Z, finiteIndexInProof_14, ζ, T₀, hZImpl, hloc⟩ := hA
  obtain ⟨_, hD, hL⟩ := hS
  obtain ⟨hθ, ⟨μ, hμ0, arithmeticEffectiveForm_60, hAevalGt_4⟩, -, hr, -, -, -, -⟩ := hD
  obtain ⟨K₂, _, _, _, _, i, i', s, s', hind, hgen⟩ := existsAlgebraicIndependentElim S hloc hZImpl.2.1 hZImpl.2.2.1
  have hValueNeZero_28 := (GConditionCondition.specialisesInProof_3 S hloc S.E p).lamNeZero hZImpl.2.1 hp hxb
  have hSpecialisesIdentity_5 := (GConditionCondition.specialisesInProof_3 S hloc S.E q).lamNeZero hZImpl.2.1 hq hyb
  obtain ⟨aevalInProof_83, aevalInProof_88, hspec⟩ := hgen b b' hValueNeZero_28 hSpecialisesIdentity_5
  have hspImpl := hspec p q x y hp hq hxb hyb
  have : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  have : CharZero K₂ := charZero_of_injective_algebraMap (algebraMap S.E K₂).injective
  set X₀ : Fin (S.r + 1) → K₂ := fun l => s * (i (ζ l) / i (ζ b))
  set Y₀ : Fin (S.r + 1) → K₂ := fun l => s' * (i' (ζ l) / i' (ζ b'))
  have ha₀ : aeval (Sum.elim X₀ Y₀) d₀ ≠ 0 := fun h0 => ha (by
    have := hspImpl (MvPolynomial.map (algebraMap S.k S.E) d₀) (by rw [aeval_map_algebraMap]; exact h0)
    rwa [aeval_map_algebraMap] at this)
  have hRep_2 : X₀ b ≠ 0 := by
    simp only [X₀, div_self ((map_ne_zero i).2 hValueNeZero_28), mul_one]
    exact hind.ne_zero (Sum.inl (Sum.inr ()))
  have hRep_3 : Y₀ b' ≠ 0 := by
    simp only [Y₀, div_self ((map_ne_zero i').2 hSpecialisesIdentity_5), mul_one]
    exact hind.ne_zero (Sum.inr (Sum.inr ()))
  have hmem := aevalMemAdjoin_4 S hθ (lawMemMvPolynomial S) aevalInProof_83 aevalInProof_88 (hΛ b) (hΛ b') hRep_2 hRep_3 ha₀
  set eisensteinSeriesUpperHalfPlane : (T₀ ⊕ Unit) ⊕ (T₀ ⊕ Unit) → K₂ :=
    Sum.elim (Sum.elim (fun t : T₀ => i (ζ t)) fun _ => s) (Sum.elim (fun t : T₀ => i' (ζ t)) fun _ => s')
  let MatrixMulApplyCondition := repInProof_7 eisensteinSeriesUpperHalfPlane (hind.restrictScalars (algebraMap ℚ S.E).injective)
  have hA := hT.1.algOfSizeNatAbs
  have h4 : ∀ c, 4 ≤ G c := fun c => by have := addBound_165 hG c; omega
  have hDerivativeIdentity_2 : g ≤ G g := (NumberFieldFinrankCondition_48.bStrictBound hG g).le
  have hθs : AlgOfSize g MatrixMulApplyCondition.y (algebraMap S.k K₂ θ) := algOfSizeDep _ hμ0 arithmeticEffectiveForm_60 hAevalGt_4
  have hcoord : ∀ (f : K₀ →ₐ[S.E] K₂) (j : T₀ → (T₀ ⊕ Unit) ⊕ (T₀ ⊕ Unit)), Function.Injective j →
      (∀ t, eisensteinSeriesUpperHalfPlane (j t) = f (ζ t)) → ∀ (c : K₂), AlgOfSize 2 MatrixMulApplyCondition.y c →
      ∀ o, ∀ l, AlgOfSize (G^[4] g) MatrixMulApplyCondition.y (c * (f (ζ l) / f (ζ o))) := by
    intro f j hj hjy c hc o l
    have hz : ∀ m, AlgOfSize g MatrixMulApplyCondition.y (f (ζ m)) := fun m =>
      algOfSizeGtAlgebraMap (f : K₀ →+* K₂) (w := fun t : T₀ => ζ t) j hj hjy (hZImpl.2.2.2 m)
    have hinv := SizeCalculus.AlgOfSizeNatAbsCondition.fderivIdentity hA (hz o)
    have h1 := (hA MatrixMulApplyCondition (G g) _ _ ((hz l).mono hDerivativeIdentity_2) hinv).2.1
    have h2 := (hA MatrixMulApplyCondition (G (G g)) _ _ (hc.mono ((h4 _).trans' (by omega))) h1).2.1
    rw [div_eq_mul_inv]
    refine h2.mono ?_
    exact monotoneGtPow hG g (i := 3) (j := 4) (by omega)
  have hXs : ∀ l, AlgOfSize (G^[4] g) MatrixMulApplyCondition.y (X₀ l) :=
    hcoord i (fun t => Sum.inl (Sum.inl t)) (fun _ _ h => by simpa using h) (fun _ => rfl) s
      (algOfSizeOfDigitsFin eisensteinSeriesUpperHalfPlane (Sum.inl (Sum.inr ()))) b
  have hYLeS : ∀ l, AlgOfSize (G^[4] g) MatrixMulApplyCondition.y (Y₀ l) :=
    hcoord i' (fun t => Sum.inr (Sum.inl t)) (fun _ _ h => by simpa using h) (fun _ => rfl) s'
      (algOfSizeOfDigitsFin eisensteinSeriesUpperHalfPlane (Sum.inr (Sum.inr ()))) b'
  have hT₀ : T₀.card ≤ S.r + 1 := (Finset.card_le_univ T₀).trans (by simp)
  have hτ : Fintype.card MatrixMulApplyCondition.τ ≤ G g := by
    have := addBound_165 hG g
    simp only [MatrixMulApplyCondition, repInProof_7, Fintype.card_sum, Fintype.card_coe, Fintype.card_unit]
    omega
  obtain ⟨finInfLeD, hHrank⟩ := famMvPolynomial hT.1 hG S hL hr MatrixMulApplyCondition hτ hθs hXs hYLeS b b' hd₀
  have hPowEqTrans : G g ≤ G (G^[8] g) := hG.1 ((NumberFieldFinrankCondition_48.addLeMax hG g 8).trans' (by omega))
  obtain ⟨P, hP⟩ := monicEqZero hT.1 finInfLeD (fun l => (algOfSizeOfDigitsFin eisensteinSeriesUpperHalfPlane l).mono ((h4 _).trans' (by omega)))
    (hτ.trans hPowEqTrans) hHrank ha₀ hmem
  exact ⟨P, aevalIdentity_370 S θ (mvPolynomialInProof_584 S) b b' d₀ hspImpl (mul_ne_zero (mul_ne_zero hxb hyb) ha) _ P hP⟩

theorem algebraMapMemO_8 {σ k E : Type} [Field k] [Field E] [Algebra k E] (O : ValuationSubring E) {θ : k}
    (hθ : algebraMap k E θ ∈ O) (q : MvPolynomial (Option σ) ℤ) (α : σ →₀ ℕ) :
    algebraMap k E ((aeval (fun o : Option σ => o.elim (C θ) X) q).coeff α) ∈ O := by
  classical
  induction q using MvPolynomial.induction_on generalizing α with
  | C a =>
    rw [aeval_C, MvPolynomial.algebraMap_apply, coeff_C]
    split_ifs
    · simp [intCast_mem]
    · rw [map_zero]; exact O.zero_mem
  | add p q hp hq => simpa [map_add] using add_mem (hp α) (hq α)
  | mul_X p o hp =>
    rcases o with _ | s
    · rw [map_mul, aeval_X, Option.elim_none, mul_comm, coeff_C_mul, map_mul]
      exact mul_mem hθ (hp α)
    · rw [map_mul, aeval_X, Option.elim_some, coeff_mul_X']
      split_ifs
      · exact hp _
      · rw [map_zero]; exact O.zero_mem

theorem mvPolynomialDistinct_5 {S : UltrafilterTendstoTendstoCharZero} (hΛ : ∀ b, S.ω.Λ b = ∅) (O : ValuationSubring S.E) (p : S.G.Point S.E) :
    ∃ x, p.SrcCompatAevalIffTgtData x ∧ S.FamIsAlgebraicCondition O x := by
  obtain ⟨m, -, hm⟩ := Finset.exists_max_image Finset.univ (fun l => O.valuation (p.1.rep l)) Finset.univ_nonempty
  have hNeInProof : p.1.rep m ≠ 0 := by
    intro h0
    apply (LogForms.Point.repInProof p).lamNeZero
    funext l
    have := hm l (Finset.mem_univ l)
    rw [h0, map_zero] at this
    exact (map_eq_zero O.valuation).1 (le_antisymm this zero_le)
  refine ⟨(p.1.rep m)⁻¹ • p.1.rep, (LogForms.Point.repInProof p).smul (inv_ne_zero hNeInProof), fun l => ?_, m, hΛ m, ?_⟩
  · rw [Pi.smul_apply, smul_eq_mul, ← O.valuation_le_one_iff, map_mul, map_inv₀, mul_comm]
    have h1 : O.valuation (p.1.rep m) ≠ 0 := (map_ne_zero _).2 hNeInProof
    calc O.valuation (p.1.rep l) * (O.valuation (p.1.rep m))⁻¹
        ≤ O.valuation (p.1.rep m) * (O.valuation (p.1.rep m))⁻¹ := mul_le_mul_left (hm l (Finset.mem_univ l)) _
      _ = 1 := mul_inv_cancel₀ h1
  · rw [Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ hNeInProof, map_one]

end PointConditionCondition_4

open PointConditionCondition_4 in
theorem charZeroCharZeroOfInjectiveAlgebra_14 : PointConditionCondition_4 := by
  intro G G' hJImpl hT S g θ hA
  classical
  have hG := hJImpl.1
  have : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  have hA0Impl := hA
  obtain ⟨⟨_, hD, hL⟩, hΛ, -⟩ := hA0Impl
  obtain ⟨-, ⟨μ, hμ0, arithmeticEffectiveForm_60, hAevalGt_4⟩, -⟩ := hD
  set R := (2 ^ G (G (G^[8] g))).factorial
  have hR0Impl : (R : S.E) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have factorialInProof_189 : R ≤ G^[12] g := by
    calc R ≤ G (2 ^ G (G (G^[8] g))) := NumberFieldFinrankCondition_48.factorialLeExp hG _
      _ ≤ G (G (G (G (G^[8] g)))) := hG.1 (NumberFieldFinrankCondition_48.powLeExp hG _)
      _ = G^[12] g := by simp only [powIdentity_210 (G := G)]
  have h12 : G^[12] g + 2 ≤ G' g := by
    have key : G^[2] (G^[12] g) ≤ G' g := by
      rw [← Function.iterate_add_apply]
      exact NumberFieldFinrankCondition_48.powBoundInProof_38 hJImpl g (by norm_num)
    change G (G (G^[12] g)) ≤ G' g at key
    have a1 := NumberFieldFinrankCondition_48.bStrictBound hG (G^[12] g)
    have a2 := NumberFieldFinrankCondition_48.bStrictBound hG (G (G^[12] g))
    omega
  have hAddEqLeSelfPow : g ≤ G' g := (NumberFieldFinrankCondition_48.addLeMax hG g 12).trans' (by omega) |>.trans (by omega)
  refine ⟨{algebraMap S.k S.E θ, (R : S.E)⁻¹}, ⟨(Finset.card_le_two).trans (by omega), fun t ht => ?_⟩,
    fun O hO => ?_⟩
  · rcases Finset.mem_insert.1 ht with rfl | ht
    · exact ⟨μ, hμ0, arithmeticEffectiveForm_60.mono hAddEqLeSelfPow, (aevalEqEval_3 (algebraMap S.k S.E) (fun _ => θ) μ).symm.trans
        (by rw [hAevalGt_4, map_zero])⟩
    · rw [Finset.mem_singleton.1 ht]
      refine ⟨C (R : ℤ) * X () - 1, fun h0 => ?_, ?_, ?_⟩
      · have := congrArg (MvPolynomial.eval fun _ : Unit => (0 : ℤ)) h0
        simp at this
      · have h1 : Bounded (G^[12] g) (C (R : ℤ) : MvPolynomial Unit ℤ) := boundedDegreeMvPolynomial_4 _ (by
          have := Nat.lt_two_pow_self (n := G^[12] g)
          simp only [Int.natAbs_natCast]
          omega)
        exact (((h1.mul (boundedDegreeMvPolynomial ())).intermediateFieldGt (boundedDegreeMvPolynomial_2 _))).mono (by omega)
      · simp [hR0Impl]
  have hAlgebraMapEqMemInsertSelf : algebraMap S.k S.E θ ∈ O := hO _ (Finset.mem_insert_self _ _)
  have hAintInProof : (R : S.E)⁻¹ ∈ O := hO _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have hValueEqZero_16 : O.valuation (R : S.E) = 1 := by
    have h1 := (O.valuation_le_one_iff _).2 hAintInProof
    have h2 : O.valuation (R : S.E) ≤ 1 := (O.valuation_le_one_iff _).2 (natCast_mem O R)
    have h3 := congrArg O.valuation (mul_inv_cancel₀ hR0Impl)
    rw [map_mul, map_one] at h3
    refine le_antisymm h2 ?_
    by_contra h4
    exact absurd h3 (ne_of_lt ((mul_le_of_le_one_right' h1).trans_lt (not_le.1 h4)))
  have hcoeff : ∀ j l, ∀ t ∈ (S.G.law j l).coeffs, algebraMap S.k S.E t ∈ O := by
    intro j l t ht
    obtain ⟨α, -, rfl⟩ := (MvPolynomial.mem_coeffs_iff).1 ht
    obtain ⟨q, -, e⟩ := hL j l
    rw [← e]
    exact algebraMapMemO_8 O hAlgebraMapEqMemInsertSelf q α
  have hmainImpl : ∀ (p q : S.G.Point S.E) x y, p.SrcCompatAevalIffTgtData x → q.SrcCompatAevalIffTgtData y → S.FamIsAlgebraicCondition O x → S.FamIsAlgebraicCondition O y →
      ∃ j, S.FamIsAlgebraicCondition O fun l => aeval (Sum.elim x y) (S.G.law j l) := by
    intro p q x y hp hq hx hy
    obtain ⟨hxO, b, -, hxb⟩ := hx
    obtain ⟨hyO, b', -, hyb⟩ := hy
    have hElimIdentity_23 : ∀ s, Sum.elim x y s ∈ O := by rintro (s | s) <;> simp [hxO, hyO]
    have hb0Impl : x b ≠ 0 := fun h => by simp [h] at hxb
    have hAlgebraMapNeMapNeZero : y b' ≠ 0 := fun h => by simp [h] at hyb
    obtain ⟨j₁, l₁, h₁⟩ := S.G.complete _ p q x y hp hq
    obtain ⟨⟨j, l⟩, -, hmax⟩ := Finset.exists_max_image Finset.univ
      (fun p : Fin S.G.n × Fin (S.r + 1) => O.valuation (aeval (Sum.elim x y) (S.G.law p.1 p.2)))
      ⟨(j₁, l₁), Finset.mem_univ _⟩
    set a := aeval (Sum.elim x y) (S.G.law j l)
    have ha : a ≠ 0 := by
      intro h0
      have h0Impl : O.valuation a = 0 := by rw [h0, map_zero]
      have := hmax (j₁, l₁) (Finset.mem_univ _)
      rw [h0Impl] at this
      exact h₁ ((map_eq_zero O.valuation).1 (le_antisymm this zero_le))
    have haO : ∀ j' l', aeval (Sum.elim x y) (S.G.law j' l') ∈ O := fun j' l' =>
      MvPolynomialHomogeneousCondition.aevalMemAdjoin O _ (hcoeff j' l') hElimIdentity_23
    obtain ⟨P, hP⟩ := factorialEqAeval hT hG hA hp hq hb0Impl hAlgebraMapNeMapNeZero (lawMemMvPolynomial S j l) ha
    have hMemOrInvMemIdentity : ∀ t : S.E, O.valuation t = 1 → t⁻¹ ∈ O := fun t ht =>
      (O.valuation_le_one_iff _).1 (by rw [map_inv₀, ht, inv_one])
    have hav : O.valuation a ≠ 0 := (map_ne_zero _).2 ha
    have hValuationBound_2 : ∀ i, rangeEqTop S θ (mvPolynomialInProof_584 S) x y b b' a i ∈ O := by
      rintro (_ | _ | s | (_ | _) | d)
      · exact haO j l
      · exact hAlgebraMapEqMemInsertSelf
      · exact hElimIdentity_23 s
      · exact hMemOrInvMemIdentity _ hyb
      · exact hMemOrInvMemIdentity _ hxb
      · obtain ⟨⟨j', l'⟩, -, hd⟩ := Finset.mem_image.1 d.2
        change aeval (Sum.elim x y) d.1 / a ∈ O
        rw [← hd, ← O.valuation_le_one_iff, map_div₀, div_le_one₀ (zero_lt_iff.2 hav)]
        exact hmax (j', l') (Finset.mem_univ _)
    have hMulIdentity_11 : ∀ Q : MvPolynomial (applyNonneg S (mvPolynomialInProof_584 S)) ℤ, aeval (rangeEqTop S θ (mvPolynomialInProof_584 S) x y b b' a) Q ∈ O := by
      intro Q
      induction Q using MvPolynomial.induction_on with
      | C c => simp [intCast_mem]
      | add p q hp hq => rw [map_add]; exact add_mem hp hq
      | mul_X p i hp => rw [map_mul, aeval_X]; exact mul_mem hp (hValuationBound_2 i)
    have h1 : O.valuation (aeval (rangeEqTop S θ (mvPolynomialInProof_584 S) x y b b' a) P) ≤ 1 := (O.valuation_le_one_iff _).2 (hMulIdentity_11 P)
    have h2 := congrArg O.valuation hP
    rw [map_mul, hValueEqZero_16] at h2
    have h3 : O.valuation a ≤ 1 := (O.valuation_le_one_iff _).2 (haO j l)
    have hvImpl : O.valuation a = 1 := by
      refine le_antisymm h3 ?_
      by_contra h4
      exact absurd h2 (ne_of_lt ((mul_le_of_le_one_right' h1).trans_lt (not_le.1 h4))).symm
    exact ⟨j, fun l' => haO j l', l, hΛ l, hvImpl⟩
  refine ⟨fun j l α => ?_, ?_, hmainImpl⟩
  · obtain ⟨q, -, e⟩ := hL j l
    rw [← e]
    exact algebraMapMemO_8 O hAlgebraMapEqMemInsertSelf q α
  · obtain ⟨x, hx, hxp⟩ := mvPolynomialDistinct_5 hΛ O 0
    obtain ⟨j, hj⟩ := hmainImpl 0 0 x x hx hx hxp hxp
    have h0 := ValuationSubringAddSubgroupCondition.subGtAeval hx hx hj
    rw [sub_self] at h0
    exact ⟨_, h0, hj⟩

end Corollaries.LogCotangent
