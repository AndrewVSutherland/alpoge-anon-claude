module
public import P.FixedDegreeWittMethod.LocalValuationBounds.ArithmeticSubmoduleMatrixCondition

@[expose] public section

open scoped BigOperators

noncomputable section

namespace Arithmetic.WittVectorMethod.Loc

open Polynomial NumberField Arithmetic.WittVectorMethod.Core

theorem algebraMapIdentity_100 {γ ι L : Type} [Field L] [NumberField L] (c : γ → ℤ) (t : ι → ℚ) :
    (algebraMap ℚ L).comp (polynomialAlgebraicNumbers c t) = polynomialAlgebraicNumbers c fun l => (t l : L) := by
  refine MvPolynomial.ringHom_ext (fun r => by simp [polynomialAlgebraicNumbers]) fun i => ?_
  cases i <;> simp [polynomialAlgebraicNumbers, eq_ratCast]

theorem mvPolynomialGt_14 {γ σ ν ζ φ S : Type} [CommRing S] {δ : ℕ} (c : γ → ℤ)
    (x : σ ⊕ ArithmeticSubmoduleMatrixCarrier ν ζ φ δ → S) :
    (polynomialAlgebraicNumbers c x).comp (MvPolynomial.rename (R := ℤ) (Sum.map id (toLexIdentity (ζ := ζ) (φ := φ) (δ := δ)))).toRingHom =
      polynomialAlgebraicNumbers c (x ∘ toLexIdentity) := by
  refine MvPolynomial.ringHom_ext (fun r => by simp [polynomialAlgebraicNumbers]) fun i => ?_
  cases i <;> simp [polynomialAlgebraicNumbers, toLexIdentity]

theorem evalEqCoeff_27 {R S : Type} [CommSemiring R] [CommSemiring S] (f : R →+* S) {p : R[X]} {n : ℕ}
    (hp : p.degree < n) (x : S) : p.eval₂ f x = ∑ k : Fin n, f (p.coeff k) * x ^ (k : ℕ) := by
  by_cases h0 : p = 0
  · simp [h0]
  · rw [eval₂_eq_sum_range' f ((natDegree_lt_iff_degree_lt h0).2 hp) x,
      Fin.sum_univ_eq_sum_range (fun k => f (p.coeff k) * x ^ k) n]

def inlCoeff {ζ : Type} {δ : ℕ} (θ e' : ζ → ℚ[X]) (e : ℚ[X]) (vp β : ℚ) : Yv ζ δ → ℚ
  | .inl (i, j, k) => if j = 0 then (θ i).coeff k else (e' i).coeff k
  | .inr (.inl k) => e.coeff k
  | .inr (.inr j) => if j = 0 then vp else β

structure EvaInfData {B B' R η ζ : Type} [CommRing B] [CommRing B'] [CommRing R] (𝒞 : MvPolynomialSubringCondition B η ζ) (χ : B →+* R)
    (𝒞' : MvPolynomialSubringCondition B' η ζ) (χ' : B' →+* R) : Prop where
  D : χ 𝒞.D = χ' 𝒞'.D
  vp : χ 𝒞.vp = χ' 𝒞'.vp
  β : χ 𝒞.β = χ' 𝒞'.β
  W : 𝒞.W.map χ = 𝒞'.W.map χ'
  idealMvPolynomial : ∀ i, (𝒞.idealMvPolynomial i).map χ = (𝒞'.idealMvPolynomial i).map χ'
  be : ∀ x, 𝒞.be.eval₂ χ x = 𝒞'.be.eval₂ χ' x
  e : ∀ x, 𝒞.e.eval₂ χ x = 𝒞'.e.eval₂ χ' x
  y : ∀ j x, (𝒞.y j).eval₂ χ x = (𝒞'.y j).eval₂ χ' x
  polynomialMvPolynomial : ∀ i x, (𝒞.polynomialMvPolynomial i).eval₂ χ x = (𝒞'.polynomialMvPolynomial i).eval₂ χ' x
  zzImpl : ∀ i x, (𝒞.zzImpl i).eval₂ χ x = (𝒞'.zzImpl i).eval₂ χ' x
  θ : ∀ i x, (𝒞.θ i).eval₂ χ x = (𝒞'.θ i).eval₂ χ' x
  e' : ∀ i x, (𝒞.e' i).eval₂ χ x = (𝒞'.e' i).eval₂ χ' x

section Agree

variable {B B' R η ζ A : Type} {E : ζ → Type} [CommRing B] [CommRing B'] [CommRing R] [Fintype A]
  [∀ i, Fintype (E i)] {𝒞 : MvPolynomialSubringCondition B η ζ} {χ : B →+* R} {𝒞' : MvPolynomialSubringCondition B' η ζ} {χ' : B' →+* R}

def EvaInfData.oneLtLog (h : EvaInfData 𝒞 χ 𝒞' χ') (S : 𝒞'.InjInjectivePadicValNatData χ' A E) : 𝒞.InjInjectivePadicValNatData χ A E where
  Θ := S.Θ
  ρ := S.ρ
  s := S.s
  inj := S.inj
  oneLtLog := ⟨h.W.trans S.oneLtLog.1, fun i => (h.idealMvPolynomial i).trans (S.oneLtLog.2 i)⟩
  polynomialMvPolynomial := fun i a => (h.polynomialMvPolynomial i _).trans (S.polynomialMvPolynomial i a)

theorem EvaInfData.iffInf (h : EvaInfData 𝒞 χ 𝒞' χ') (S : 𝒞'.InjInjectivePadicValNatData χ' A E) (T : MatrixInProof R η ζ A E) :
    (h.oneLtLog S).SignIdentityWittVectorCondition T ↔ S.SignIdentityWittVectorCondition T := by
  simp only [MvPolynomialSubringCondition.InjInjectivePadicValNatData.SignIdentityWittVectorCondition, EvaInfData.oneLtLog, h.D, h.vp, h.β, h.be, h.e, h.y, h.θ, h.e', h.zzImpl]

theorem EvaInfData.gEqZero (h : EvaInfData 𝒞 χ 𝒞' χ') (S : 𝒞'.InjInjectivePadicValNatData χ' A E) (k₂ : ℕ) :
    (h.oneLtLog S).GeneralPositionImpl k₂ ↔ S.GeneralPositionImpl k₂ := by
  simp only [MvPolynomialSubringCondition.InjInjectivePadicValNatData.GeneralPositionImpl, EvaInfData.oneLtLog, h.D, h.vp, h.β, h.e, h.θ, h.e']

end Agree

theorem evalIdentity_91 {γ ι L : Type} [Field L] [NumberField L] (c : γ → ℤ) (t : ι → ℚ)
    (P : (MvPolynomial (γ ⊕ ι) ℤ)[X]) (x : L) :
    (P.map (polynomialAlgebraicNumbers c t)).eval₂ (algebraMap ℚ L) x = P.eval₂ (polynomialAlgebraicNumbers c fun l => (t l : L)) x := by
  rw [eval₂_map, algebraMapIdentity_100]

theorem ringHomCompApplyGt {γ ι L : Type} [Field L] [NumberField L] (c : γ → ℤ) (t : ι → ℚ)
    (P : MvPolynomial (γ ⊕ ι) ℤ) : ((polynomialAlgebraicNumbers c t P : ℚ) : L) = polynomialAlgebraicNumbers c (fun l => (t l : L)) P := by
  rw [← algebraMapIdentity_100 c t, RingHom.comp_apply, eq_ratCast]

theorem mvPolynomialGtPtsIdentity {γ σ ν η ζ φ L : Type} [Field L] [NumberField L] (𝒜 : AlgImpl γ (σ ⊕ ν) η ζ φ)
    (δ : ℕ) (c : γ → ℤ) (t : σ ⊕ ν → ℚ) (θ e' : ζ → ℚ[X]) (e : ℚ[X]) (vp β : ℚ)
    (hθ : ∀ i, (θ i).degree < δ) (heImpl : ∀ i, (e' i).degree < δ) (he : e.degree < δ)
    (t' : σ ⊕ ArithmeticSubmoduleMatrixCarrier ν ζ φ δ → ℚ) (elimPos : t' ∘ toLexIdentity = t) (infInProof_4 : ∀ v, t' (evalEqUniv none v) = inlCoeff θ e' e vp β v) :
    EvaInfData (mvPolynomialInProof_151 𝒜 δ none) (polynomialAlgebraicNumbers c fun l => (t' l : L)) ((ptsIdentity 𝒜 𝒜.inf c t).inlMemCone θ e' e vp β)
      (algebraMap ℚ L) := by
  have hχ : (polynomialAlgebraicNumbers c fun l => (t' l : L)).comp
      (MvPolynomial.rename (R := ℤ) (Sum.map id (toLexIdentity (ζ := ζ) (φ := φ) (δ := δ)))).toRingHom =
      (algebraMap ℚ L).comp (polynomialAlgebraicNumbers c t) := by
    rw [mvPolynomialGt_14, algebraMapIdentity_100, ← elimPos]
    rfl
  have hV : ∀ v, (polynomialAlgebraicNumbers c fun l => (t' l : L)) (MvPolynomial.X (Sum.inr (evalEqUniv none v))) =
      algebraMap ℚ L (inlCoeff θ e' e vp β v) := by
    intro v
    simp [polynomialAlgebraicNumbers, infInProof_4, eq_ratCast]
  have hsum : ∀ (p : ℚ[X]), p.degree < δ → ∀ (V : Fin δ → Yv ζ δ),
      (∀ k, inlCoeff θ e' e vp β (V k) = p.coeff k) → ∀ x : L,
      (∑ k : Fin δ, C (MvPolynomial.X (R := ℤ) (Sum.inr (evalEqUniv (σ := σ) (ν := ν) none (V k)) : γ ⊕ _)) *
        X ^ (k : ℕ)).eval₂ (polynomialAlgebraicNumbers c fun l => (t' l : L)) x = p.eval₂ (algebraMap ℚ L) x := by
    intro p hp V hVpImpl x
    rw [evalEqCoeff_27 _ hp x, eval₂_finset_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [eval₂_mul, eval₂_C, eval₂_X_pow, hV, hVpImpl]
  simp only [mvPolynomialInProof_151, ptsIdentity, MvPolynomialSubringCondition.inlMemCone, Option.getD_none]
  refine ⟨RingHom.congr_fun hχ 𝒜.D, by simpa [inlCoeff] using hV (.inr (.inr 0)),
    by simpa [inlCoeff] using hV (.inr (.inr 1)), ?_, fun i => ?_, fun x => ?_, fun x => ?_, fun j x => ?_,
    fun i x => ?_, fun i x => ?_, fun i x => ?_, fun i x => ?_⟩
  · rw [Polynomial.map_map, Polynomial.map_map, hχ]
  · rw [Polynomial.map_map, Polynomial.map_map, hχ]
  · rw [eval₂_map, eval₂_map, hχ]
  · exact hsum e he (fun k => .inr (.inl k)) (fun k => by simp [inlCoeff]) x
  · rw [eval₂_map, eval₂_map, hχ]
  · rw [eval₂_map, eval₂_map, hχ]
  · rw [eval₂_map, eval₂_map, hχ]
  · exact hsum (θ i) (hθ i) (fun k => .inl (i, 0, k)) (fun k => by simp [inlCoeff]) x
  · exact hsum (e' i) (heImpl i) (fun k => .inl (i, 1, k)) (fun k => by simp [inlCoeff]) x

theorem existsMinSqrtPos : ArithmeticSubmoduleMatrixCondition_11 := by
  intro realInProof_89 haveILimUnder γ σ ν η ζ φ _ _ _ _ _ 𝒜 δ k k₁ k₂ M N D' b hk₂ mvPolynomialInProof_1030
  obtain ⟨mvPolynomialSubring, uniformPoints⟩ := realInProof_89 γ σ ν η ζ φ 𝒜 δ k 𝒜.inf
  obtain ⟨cN, cardInProof_126⟩ := haveILimUnder δ k₁ k₂ (Fintype.card η + Fintype.card ζ) hk₂
  refine ⟨cN * (mvPolynomialSubring + 1), ?_⟩
  intro J c t L _ _ _ ϑ τ h hptImpl hh hy hz
  obtain ⟨A, E, _, _, _, S, a₀, _, hΘ, hA, hE, -, -, -, hτ⟩ := uniformPoints J c t L ϑ hptImpl
  obtain ⟨hPsum_3, hOfComplex, hPsum_2⟩ := hτ τ
  have hJImpl : 1 ≤ J := hptImpl.size.1
  have hD : (ptsIdentity 𝒜 𝒜.inf c t).D ≠ 0 := hptImpl.theoremProved.2.1
  have hxi : ∀ i, S.ρ i (S.s i a₀) = 𝒜.nodeInProof c t ϑ 𝒜.inf i := by
    intro i
    rw [← S.polynomialMvPolynomial i a₀, hΘ]
    exact evalIdentity_91 c t _ ϑ
  have hvalImpl : ∀ (P : (MvPolynomial (γ ⊕ (σ ⊕ ν)) ℤ)[X]) (x : L),
      aeval x (P.map (polynomialAlgebraicNumbers c t)) / (((ptsIdentity 𝒜 𝒜.inf c t).D : ℚ) : L) =
        subInProof_4 c (AlgImpl.mvPolynomialEqAeval t L) x P / polynomialAlgebraicNumbers c (AlgImpl.mvPolynomialEqAeval t L) 𝒜.D := fun P x =>
    congrArg₂ (· / ·) (by rw [aeval_def]; exact evalIdentity_91 c t P x) (ringHomCompApplyGt c t 𝒜.D)
  have submoduleSubfield_4 : ∀ j, ‖τ (aeval (S.Θ a₀) ((ptsIdentity 𝒜 𝒜.inf c t).y j) / (((ptsIdentity 𝒜 𝒜.inf c t).D : ℚ) : L))‖ ≤
      Real.exp h := fun j => by
    rw [hΘ]; exact (congrArg (fun z => ‖τ z‖) (hvalImpl _ ϑ)).le.trans (hy j)
  have onePointSubfield : ∀ i, ‖τ (aeval (S.ρ i (S.s i a₀)) ((ptsIdentity 𝒜 𝒜.inf c t).zzImpl i) /
      (((ptsIdentity 𝒜 𝒜.inf c t).D : ℚ) : L))‖ ≤ Real.exp h := fun i => by
    rw [hxi i]; exact (congrArg (fun z => ‖τ z‖) (hvalImpl _ _)).le.trans (hz i)
  have hbe : aeval (S.Θ a₀) (ptsIdentity 𝒜 𝒜.inf c t).be / (((ptsIdentity 𝒜 𝒜.inf c t).D : ℚ) : L) =
      𝒜.toSubmoduleAlg c t ϑ 𝒜.inf := by
    rw [hΘ]; exact hvalImpl _ ϑ
  obtain ⟨θ, e', e, vp, β, argumentInProof_2, leMaxRight, hRootInProof_4, hβ⟩ :=
    cardInProof_126 L η ζ A E (ptsIdentity 𝒜 𝒜.inf c t) S a₀ τ (mvPolynomialSubring * J) h hA hE le_rfl hD
      (mul_nonneg (Nat.cast_nonneg _) (by linarith)) hh hPsum_3 hOfComplex hPsum_2 submoduleSubfield_4 onePointSubfield
  have hdegImpl : ∀ p ∈ Set.range θ ∪ Set.range e' ∪ {e}, p.degree < δ := fun p hp => (argumentInProof_2.1 p hp).1
  have key : (cN : ℝ) * (mvPolynomialSubring * J + 1) ≤ ((cN * (mvPolynomialSubring + 1) : ℕ) : ℝ) * J := by
    push_cast
    nlinarith [(Nat.cast_nonneg cN : (0 : ℝ) ≤ cN), (Nat.cast_nonneg mvPolynomialSubring : (0 : ℝ) ≤ mvPolynomialSubring)]
  have filterInProof_54 : β ≠ 0 := fun h0 => leMaxRight.2.2.1 (by
    change algebraMap ℚ L β = 0
    rw [h0, map_zero])
  refine ⟨inlCoeff θ e' e vp β, fun v => ?_, by simpa [inlCoeff] using filterInProof_54, ?_, fun t' elimPos infInProof_4 => ?_⟩
  · rcases v with ⟨i, j, l⟩ | l | j
    · simp only [inlCoeff]
      split_ifs
      · exact ((argumentInProof_2.1 (θ i) (by simp)).2 l).trans key
      · exact ((argumentInProof_2.1 (e' i) (by simp)).2 l).trans key
    · exact ((argumentInProof_2.1 e (by simp)).2 l).trans key
    · simp only [inlCoeff]
      split_ifs
      · exact argumentInProof_2.2.1.trans key
      · exact argumentInProof_2.2.2.trans key
  · have : |(β : ℝ)| ≤ 2 * ‖τ (𝒜.toSubmoduleAlg c t ϑ 𝒜.inf)‖ := by rw [← hbe]; exact hβ
    simpa [inlCoeff] using this
  · have hagImpl := mvPolynomialGtPtsIdentity (L := L) 𝒜 δ c t θ e' e vp β
      (fun i => hdegImpl _ (by simp)) (fun i => hdegImpl _ (by simp)) (hdegImpl _ (by simp)) t' elimPos infInProof_4
    obtain ⟨-, hCS⟩ := mvPolynomialInProof_1030 L (polynomialAlgebraicNumbers c fun l => (t' l : L))
    obtain ⟨hHunit, hunit⟩ := hCS A E (hagImpl.oneLtLog (S.inlMemCone θ e' e vp β))
    have hPsum : polynomialAlgebraicNumbers c (fun l => (t' l : L)) D' ≠ 0 := hHunit ((hagImpl.gEqZero _ k₂).2 leMaxRight)
    refine ⟨fun h0 => hPsum (by rw [← ringHomCompApplyGt, h0, Rat.cast_zero]), fun a => ?_⟩
    obtain ⟨T, r, elimSym_2, hok, hr, hrange⟩ := hunit (isUnit_iff_ne_zero.2 hPsum)
    have realInProof_70 : r a ∈ T.formsImpl := hrange ▸ Set.mem_range_self a
    have hb := hRootInProof_4 T ((hagImpl.iffInf _ T).1 elimSym_2) hok (r a) realInProof_70
    have hra : ((polynomialAlgebraicNumbers c t' (b a) / polynomialAlgebraicNumbers c t' D' ^ N : ℚ) : L) = r a := by
      rw [Rat.cast_div, Rat.cast_pow, ringHomCompApplyGt, ringHomCompApplyGt, ← hr a]
      exact mul_div_cancel_left₀ _ (pow_ne_zero _ hPsum)
    have hnorm : ∀ x : ℚ, ‖τ (x : L)‖ = |(x : ℝ)| := fun x => by
      rw [map_ratCast, ← Complex.ofReal_ratCast, Complex.norm_real, Real.norm_eq_abs]
    rw [← hnorm, hra]
    refine hb.trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right ?_ (by linarith)))
    push_cast
    nlinarith [(Nat.cast_nonneg cN : (0 : ℝ) ≤ cN), (Nat.cast_nonneg mvPolynomialSubring : (0 : ℝ) ≤ mvPolynomialSubring)]

end Arithmetic.WittVectorMethod.Loc
