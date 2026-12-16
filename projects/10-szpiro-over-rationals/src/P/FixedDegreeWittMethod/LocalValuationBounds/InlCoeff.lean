module
public import P.FixedDegreeWittMethod.LocalValuationBounds.ArithmeticSubmoduleMatrixCondition

@[expose] public section

open scoped BigOperators
noncomputable section
namespace Arithmetic.WittVectorMethod.Loc
open Polynomial NumberField Arithmetic.WittVectorMethod.Core

theorem mvPolynomialRingHomExtEq_2 {γ ι S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S') (c : γ → ℤ) (x : ι → S) :
    f.comp (polynomialAlgebraicNumbers c x) = polynomialAlgebraicNumbers c (f ∘ x) := by
  refine MvPolynomial.ringHom_ext (fun n => ?_) (fun i => ?_)
  · simp [polynomialAlgebraicNumbers]
  · rcases i with g | l <;> simp [polynomialAlgebraicNumbers]

private theorem algebraMapIdentity_100 {γ ι L : Type} [Field L] [NumberField L] (c : γ → ℤ) (t : ι → ℚ) :
    (algebraMap ℚ L).comp (polynomialAlgebraicNumbers c t) = polynomialAlgebraicNumbers c (fun l => (t l : L)) := by
  rw [mvPolynomialRingHomExtEq_2]; congr 1

theorem algebraMapIdentity_237 {γ ι L : Type} [Field L] [NumberField L] (c : γ → ℤ) (t : ι → ℚ)
    (P : MvPolynomial (γ ⊕ ι) ℤ) : algebraMap ℚ L (polynomialAlgebraicNumbers c t P) = polynomialAlgebraicNumbers c (fun l => (t l : L)) P := by
  rw [← RingHom.comp_apply, algebraMapIdentity_100]

private theorem evalIdentity_91 {γ ι L : Type} [Field L] [NumberField L] (c : γ → ℤ) (t : ι → ℚ)
    (P : (MvPolynomial (γ ⊕ ι) ℤ)[X]) (x : L) :
    (P.map (polynomialAlgebraicNumbers c t)).eval₂ (algebraMap ℚ L) x = subInProof_4 c (fun l => (t l : L)) x P := by
  rw [eval₂_map, algebraMapIdentity_100]; rfl

theorem aevalIdentity_366 {γ ι L : Type} [Field L] [NumberField L] (c : γ → ℤ) (t : ι → ℚ)
    (P : (MvPolynomial (γ ⊕ ι) ℤ)[X]) (D : MvPolynomial (γ ⊕ ι) ℤ) (x : L) :
    aeval x (P.map (polynomialAlgebraicNumbers c t)) / ((polynomialAlgebraicNumbers c t D : ℚ) : L) =
      subInProof_4 c (fun l => (t l : L)) x P / polynomialAlgebraicNumbers c (fun l => (t l : L)) D := by
  rw [aeval_def, evalIdentity_91, ← algebraMapIdentity_237, eq_ratCast]

private theorem mvPolynomialGt_14 {γ σ ν ζ φ L : Type} [Field L] [NumberField L] {δ : ℕ} (c : γ → ℤ)
    (t : σ ⊕ ν → ℚ) (t' : σ ⊕ ArithmeticSubmoduleMatrixCarrier ν ζ φ δ → ℚ) (ht : t' ∘ toLexIdentity = t) :
    (polynomialAlgebraicNumbers c fun l => (t' l : L)).comp
        (MvPolynomial.rename (R := ℤ) (Sum.map id (toLexIdentity (ζ := ζ) (φ := φ) (δ := δ)))).toRingHom =
      (algebraMap ℚ L).comp (polynomialAlgebraicNumbers c t) := by
  subst ht
  rw [algebraMapIdentity_100]
  refine MvPolynomial.ringHom_ext (fun n => ?_) (fun i => ?_)
  · simp [polynomialAlgebraicNumbers]
  · rcases i with g | l <;> simp [polynomialAlgebraicNumbers, toLexIdentity]

theorem mvPolynomialRename_8 {γ σ ν ζ φ L : Type} [Field L] [NumberField L] {δ : ℕ} (c : γ → ℤ)
    (t : σ ⊕ ν → ℚ) (t' : σ ⊕ ArithmeticSubmoduleMatrixCarrier ν ζ φ δ → ℚ) (ht : t' ∘ toLexIdentity = t) (P : (MvPolynomial (γ ⊕ (σ ⊕ ν)) ℤ)[X]) :
    (P.map (MvPolynomial.rename (R := ℤ) (Sum.map id (toLexIdentity (ζ := ζ) (φ := φ) (δ := δ)))).toRingHom).map
      (polynomialAlgebraicNumbers c fun l => (t' l : L)) = (P.map (polynomialAlgebraicNumbers c t)).map (algebraMap ℚ L) := by
  rw [Polynomial.map_map, Polynomial.map_map, mvPolynomialGt_14 c t t' ht]

theorem mvPolynomialEqAlgebraMap_16 {γ σ ν ζ φ L : Type} [Field L] [NumberField L] {δ : ℕ} (c : γ → ℤ)
    (t' : σ ⊕ ArithmeticSubmoduleMatrixCarrier ν ζ φ δ → ℚ) (f : Option φ) (v : Yv ζ δ) :
    polynomialAlgebraicNumbers c (fun l => (t' l : L)) (MvPolynomial.X (Sum.inr (evalEqUniv f v))) = algebraMap ℚ L (t' (evalEqUniv f v)) := by
  rw [eq_ratCast]; simp [polynomialAlgebraicNumbers]

theorem sumIdentity_292 {B R : Type} [CommRing B] [CommRing R] (χ : B →+* R) (f : ℚ →+* R) {δ : ℕ}
    (u : Fin δ → B) (p : ℚ[X]) (hp : p.degree < δ) (hu : ∀ k, χ (u k) = f (p.coeff k)) :
    (∑ k : Fin δ, C (u k) * X ^ (k : ℕ)).map χ = p.map f := by
  ext n
  rw [coeff_map, coeff_map, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  by_cases hn : n < δ
  · rw [Finset.sum_eq_single ⟨n, hn⟩ (fun k _ hk => ite_eq_right fun h => hk (Fin.ext h.symm))
      (fun h => absurd (Finset.mem_univ _) h), ite_eq_left rfl, hu]
  · rw [Finset.sum_eq_zero fun (k : Fin δ) _ => ite_eq_right fun h : n = (k : ℕ) => hn (by rw [h]; exact k.2), map_zero,
      coeff_eq_zero_of_degree_lt (hp.trans_le (by exact_mod_cast not_lt.mp hn)), map_zero]

theorem evalIdentity_444 {B B' R : Type} [CommRing B] [CommRing B'] [CommRing R] {χ : B →+* R}
    {χ' : B' →+* R} {p : B[X]} {p' : B'[X]} (hp : p.map χ = p'.map χ') (x : R) :
    p.eval₂ χ x = p'.eval₂ χ' x := by
  rw [← eval_map, hp, eval_map]

structure MvPolynomialSubringCondition.PadicValNatData_2 {B B' R η ζ : Type} [CommRing B] [CommRing B'] [CommRing R] (𝒞 : MvPolynomialSubringCondition B η ζ)
    (χ : B →+* R) (𝒞' : MvPolynomialSubringCondition B' η ζ) (χ' : B' →+* R) : Prop where
  D : χ 𝒞.D = χ' 𝒞'.D
  vp : χ 𝒞.vp = χ' 𝒞'.vp
  β : χ 𝒞.β = χ' 𝒞'.β
  W : 𝒞.W.map χ = 𝒞'.W.map χ'
  be : 𝒞.be.map χ = 𝒞'.be.map χ'
  e : 𝒞.e.map χ = 𝒞'.e.map χ'
  y : ∀ j, (𝒞.y j).map χ = (𝒞'.y j).map χ'
  polynomialMvPolynomial : ∀ i, (𝒞.polynomialMvPolynomial i).map χ = (𝒞'.polynomialMvPolynomial i).map χ'
  idealMvPolynomial : ∀ i, (𝒞.idealMvPolynomial i).map χ = (𝒞'.idealMvPolynomial i).map χ'
  zzImpl : ∀ i, (𝒞.zzImpl i).map χ = (𝒞'.zzImpl i).map χ'
  θ : ∀ i, (𝒞.θ i).map χ = (𝒞'.θ i).map χ'
  e' : ∀ i, (𝒞.e' i).map χ = (𝒞'.e' i).map χ'

section
variable {B B' R η ζ A : Type} {E : ζ → Type} [CommRing B] [CommRing B'] [CommRing R] [Fintype A]
  [∀ i, Fintype (E i)] {𝒞 : MvPolynomialSubringCondition B η ζ} {χ : B →+* R} {𝒞' : MvPolynomialSubringCondition B' η ζ} {χ' : B' →+* R}

def MvPolynomialSubringCondition.InjInjectivePadicValNatData.injEvalIdentity (h : 𝒞.PadicValNatData_2 χ 𝒞' χ') (S : 𝒞'.InjInjectivePadicValNatData χ' A E) : 𝒞.InjInjectivePadicValNatData χ A E where
  Θ := S.Θ
  ρ := S.ρ
  s := S.s
  inj := S.inj
  oneLtLog := ⟨by rw [h.W]; exact S.oneLtLog.1, fun i => by rw [h.idealMvPolynomial i]; exact S.oneLtLog.2 i⟩
  polynomialMvPolynomial i a := (evalIdentity_444 (h.polynomialMvPolynomial i) _).trans (S.polynomialMvPolynomial i a)

theorem MvPolynomialSubringCondition.InjInjectivePadicValNatData.generalPosition_8 (h : 𝒞.PadicValNatData_2 χ 𝒞' χ') (S : 𝒞'.InjInjectivePadicValNatData χ' A E) {k₂ : ℕ}
    (hS : S.GeneralPositionImpl k₂) : (S.injEvalIdentity h).GeneralPositionImpl k₂ := by
  obtain ⟨h1, h2, h3, h4, h5, h6Impl⟩ := hS
  refine ⟨by rw [h.D]; exact h1, by rw [h.vp]; exact h2, by rw [h.β]; exact h3,
    fun i x y hxy => h4 i ?_, fun i σ => ?_, ?_⟩
  · simp only [evalIdentity_444 (h.θ i)] at hxy; exact hxy
  · rw [evalIdentity_444 (h.e' i)]; exact h5 i σ
  · simp only [evalIdentity_444 h.e]; exact h6Impl

theorem MvPolynomialSubringCondition.InjInjectivePadicValNatData.evalIdentity_233 (h : 𝒞.PadicValNatData_2 χ 𝒞' χ') (S : 𝒞'.InjInjectivePadicValNatData χ' A E) {T : MatrixInProof R η ζ A E}
    (hT : (S.injEvalIdentity h).SignIdentityWittVectorCondition T) : S.SignIdentityWittVectorCondition T := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hT
  refine ⟨h1, h2.trans h.vp, h3.trans h.β, fun i σ => ⟨?_, ?_, ?_⟩, fun a => ⟨?_, ?_, fun j => ?_⟩⟩
  · exact (h4 i σ).1.trans (evalIdentity_444 (h.θ i) _)
  · exact (h4 i σ).2.1.trans (evalIdentity_444 (h.e' i) _)
  · rw [← h.D]; exact (h4 i σ).2.2.trans (evalIdentity_444 (h.zzImpl i) _)
  · exact (h5 a).1.trans (evalIdentity_444 h.e _)
  · rw [← h.D]; exact (h5 a).2.1.trans (evalIdentity_444 h.be _)
  · rw [← h.D]; exact ((h5 a).2.2 j).trans (evalIdentity_444 (h.y j) _)
end

def inlCoeff_5 {ζ : Type} (δ : ℕ) (θ e' : ζ → ℚ[X]) (e : ℚ[X]) (vp β : ℚ) : Yv ζ δ → ℚ
  | .inl (i, j, k) => (![θ i, e' i] j).coeff k
  | .inr (.inl k) => e.coeff k
  | .inr (.inr j) => ![vp, β] j

theorem applyNatCastLeOneNotGe : ArithmeticSubmoduleMatrixCondition_12 := by
  intro realInProof_89 padicValNatInProof_5 psumInProof_5 psumInProof_4 γ σ ν η ζ φ _ _ _ _ _ 𝒜 δ k k₁ k₂ M N g D' b hk₂ mvPolynomialInProof_1030
  obtain ⟨eSImpl, hS⟩ := realInProof_89 γ σ ν η ζ φ 𝒜 δ k g
  obtain ⟨cN, hN⟩ := padicValNatInProof_5 δ k₁ k₂ hk₂
  refine ⟨cN * (1 + eSImpl + k), fun J c t L _ _ _ ϑ Ps w hptImpl hAevalIdentity_9 hPs => ?_⟩
  obtain ⟨A, E, _, _, _, S, a₀, V, hΘ, hA, hE, hV0, hVJ, hfin, -⟩ := hS J c t L ϑ hptImpl
  obtain ⟨w', hw'⟩ : ∃ w' : ℕ → PrImpl L, ∀ p : Nat.Primes, w' p = w p :=
    ⟨fun n => if h : n.Prime then w ⟨n, h⟩ else w ⟨2, Nat.prime_two⟩, fun p => dite_eq_left p.2⟩
  have hx : ∀ i, S.ρ i (S.s i a₀) = 𝒜.nodeInProof c t ϑ g i := fun i => by
    rw [← S.polynomialMvPolynomial i a₀, hΘ]; exact evalIdentity_91 c t (𝒜.polynomialMvPolynomial g i) ϑ
  obtain ⟨θ, e', e, vp, β, hValuationIdentity_2, leMaxRight, hq⟩ := hN L η ζ A E (ptsIdentity 𝒜 g c t) S a₀ (𝒜.multiplicityLeMul g)
    (Ps.image fun p : Nat.Primes => (p : ℕ)) w' (fun q => padicValNat q V) hptImpl.field.1 hA hE
    hptImpl.theoremProved.2.1 (by
      intro q hq
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
      obtain ⟨aevalSubalgebraCoe_2, hyv, hzvImpl, hcrImpl⟩ := hPs p hp
      obtain ⟨h1, h2, h3, h4, h5⟩ := hfin (w p) p aevalSubalgebraCoe_2
      rw [hw' p]
      refine ⟨aevalSubalgebraCoe_2, h1, h2, h3, h4, fun j => ?_, fun i => ?_, h5, fun hc => ⟨(hcrImpl hc).1, fun i => ?_⟩⟩
      · show (w p).valuation L (aeval (S.Θ a₀) ((𝒜.y g j).map (polynomialAlgebraicNumbers c t)) / ((polynomialAlgebraicNumbers c t 𝒜.D : ℚ) : L)) ≤
          (w p).valuation L (((p : ℕ) : L) ^ (0 : ℤ))
        rw [hΘ, aevalIdentity_366, zpow_zero, map_one]; exact hyv j
      · show (w p).valuation L (aeval (S.ρ i (S.s i a₀)) ((𝒜.zzImpl g i).map (polynomialAlgebraicNumbers c t)) /
          ((polynomialAlgebraicNumbers c t 𝒜.D : ℚ) : L)) ≤ (w p).valuation L (((p : ℕ) : L) ^ (0 : ℤ))
        rw [hx i, aevalIdentity_366, zpow_zero, map_one]; exact hzvImpl i
      · rw [hx i]; exact (hcrImpl hc).2 i)
  have hH : (cN : ℝ) * (1 + ∑ q ∈ Ps.image (fun p : Nat.Primes => (p : ℕ)),
      ((padicValNat q V : ℝ) + 1) * Real.log q) ≤ ((cN * (1 + eSImpl + k) : ℕ) : ℝ) * J := by
    have hBallMembership := psumInProof_5 V (Ps.image fun p : Nat.Primes => (p : ℕ)) hV0 fun q hq => by
      obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hq; exact p.2
    have hsum : ∑ q ∈ Ps.image (fun p : Nat.Primes => (p : ℕ)), Real.log q ≤ k * J := by
      rw [Finset.sum_image (g := fun p : Nat.Primes => (p : ℕ)) fun a _ b _ h => Subtype.ext h]; exact hAevalIdentity_9
    rw [← sub_nonneg]
    have hJImpl := hptImpl.size.1
    have cardInProof_126 : (0 : ℝ) ≤ cN := Nat.cast_nonneg _
    have hsplit : ∑ q ∈ Ps.image (fun p : Nat.Primes => (p : ℕ)), ((padicValNat q V : ℝ) + 1) * Real.log q =
        ∑ q ∈ Ps.image (fun p : Nat.Primes => (p : ℕ)), (padicValNat q V : ℝ) * Real.log q +
          ∑ q ∈ Ps.image (fun p : Nat.Primes => (p : ℕ)), Real.log q := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun q _ => by ring
    rw [hsplit]; push_cast
    nlinarith [mul_le_mul_of_nonneg_left (add_le_add (hBallMembership.trans hVJ) hsum) cardInProof_126,
      mul_le_mul_of_nonneg_left hJImpl cardInProof_126]
  refine ⟨inlCoeff_5 δ θ e' e vp β, fun v => ?_,
    fun h0 => leMaxRight.2.2.1 (by show algebraMap ℚ L β = 0; rw [show β = 0 from h0, map_zero]),
    fun p hp => ?_, fun t' ht hY => ?_⟩
  · rcases v with ⟨i, j, k⟩ | k | j
    · fin_cases j
      · exact ((hValuationIdentity_2.1 (θ i) (by simp)).2 k).trans hH
      · exact ((hValuationIdentity_2.1 (e' i) (by simp)).2 k).trans hH
    · exact ((hValuationIdentity_2.1 e (by simp)).2 k).trans hH
    · fin_cases j
      · exact hValuationIdentity_2.2.1.trans hH
      · exact hValuationIdentity_2.2.2.trans hH
  · have hbv : aeval (S.Θ a₀) ((𝒜.be g).map (polynomialAlgebraicNumbers c t)) / ((polynomialAlgebraicNumbers c t 𝒜.D : ℚ) : L) = 𝒜.toSubmoduleAlg c t ϑ g := by
      rw [hΘ]; exact aevalIdentity_366 c t (𝒜.be g) 𝒜.D ϑ
    have hov := (hq p (Finset.mem_image_of_mem _ hp)).2
    rw [hw' p] at hov
    rw [← hbv]; exact hov
  · have hdegImpl : ∀ a ∈ Set.range θ ∪ Set.range e' ∪ {e}, a.degree < δ := fun a ha => (hValuationIdentity_2.1 a ha).1
    have hSI : (mvPolynomialInProof_151 𝒜 δ (some g)).PadicValNatData_2 (polynomialAlgebraicNumbers c fun l => (t' l : L))
        ((ptsIdentity 𝒜 g c t).inlMemCone θ e' e vp β) (algebraMap ℚ L) :=
      { D := RingHom.congr_fun (mvPolynomialGt_14 c t t' ht) 𝒜.D
        vp := (mvPolynomialEqAlgebraMap_16 c t' (some g) (.inr (.inr 0))).trans (by rw [hY]; rfl)
        β := (mvPolynomialEqAlgebraMap_16 c t' (some g) (.inr (.inr 1))).trans (by rw [hY]; rfl)
        W := mvPolynomialRename_8 c t t' ht 𝒜.W
        be := mvPolynomialRename_8 c t t' ht (𝒜.be g)
        e := sumIdentity_292 _ _ (fun k => MvPolynomial.X (Sum.inr (evalEqUniv (σ := σ) (some g) (.inr (.inl k)))))
          e (hdegImpl e (by simp)) fun k => (mvPolynomialEqAlgebraMap_16 c t' (some g) (.inr (.inl k))).trans (by rw [hY]; rfl)
        y := fun j => mvPolynomialRename_8 c t t' ht (𝒜.y g j)
        polynomialMvPolynomial := fun i => mvPolynomialRename_8 c t t' ht (𝒜.polynomialMvPolynomial g i)
        idealMvPolynomial := fun i => mvPolynomialRename_8 c t t' ht (𝒜.idealMvPolynomial g i)
        zzImpl := fun i => mvPolynomialRename_8 c t t' ht (𝒜.zzImpl g i)
        θ := fun i => sumIdentity_292 _ _
          (fun k => MvPolynomial.X (Sum.inr (evalEqUniv (σ := σ) (some g) (.inl (i, 0, k))))) (θ i) (hdegImpl _ (by simp))
          fun k => (mvPolynomialEqAlgebraMap_16 c t' (some g) (.inl (i, 0, k))).trans (by rw [hY]; rfl)
        e' := fun i => sumIdentity_292 _ _
          (fun k => MvPolynomial.X (Sum.inr (evalEqUniv (σ := σ) (some g) (.inl (i, 1, k))))) (e' i) (hdegImpl _ (by simp))
          fun k => (mvPolynomialEqAlgebraMap_16 c t' (some g) (.inl (i, 1, k))).trans (by rw [hY]; rfl) }
    obtain ⟨-, hC⟩ := mvPolynomialInProof_1030 L (polynomialAlgebraicNumbers c fun l => (t' l : L))
    obtain ⟨hgen, hunit⟩ := hC A E ((S.inlMemCone θ e' e vp β).injEvalIdentity hSI)
    have hOrder_3 := hgen (MvPolynomialSubringCondition.InjInjectivePadicValNatData.generalPosition_8 hSI _ leMaxRight)
    have hχ : ∀ P, polynomialAlgebraicNumbers c (fun l => (t' l : L)) P = ((polynomialAlgebraicNumbers c t' P : ℚ) : L) := fun P => by
      rw [← algebraMapIdentity_237, eq_ratCast]
    have hValueNonneg_52 : polynomialAlgebraicNumbers c t' D' ≠ 0 := fun h => hOrder_3 (by rw [hχ, h, Rat.cast_zero])
    obtain ⟨T, r, hSubalgebraIdentity_5, epInProof_3, hr, hrange⟩ := hunit (isUnit_iff_ne_zero.mpr hOrder_3)
    refine ⟨hValueNonneg_52, fun p hp a => ?_⟩
    have logSc := (hq p (Finset.mem_image_of_mem _ hp)).1 T (MvPolynomialSubringCondition.InjInjectivePadicValNatData.evalIdentity_233 hSI _ hSubalgebraIdentity_5) epInProof_3 (r a)
      (by rw [← hrange]; exact Set.mem_range_self a)
    rw [hw' p] at logSc
    have hra : r a = ((polynomialAlgebraicNumbers c t' (b a) / polynomialAlgebraicNumbers c t' D' ^ N : ℚ) : L) := by
      have h1 := hr a
      rw [hχ, hχ] at h1
      rw [Rat.cast_div, Rat.cast_pow, eq_div_iff (pow_ne_zero _ (by exact_mod_cast hValueNonneg_52)), mul_comm]
      exact h1
    rw [hra] at logSc
    by_cases hx0 : polynomialAlgebraicNumbers c t' (b a) / polynomialAlgebraicNumbers c t' D' ^ N = 0
    · simp [hx0]
    · exact (psumInProof_4 L (w p) p 0 _ (hPs p hp).1 hx0).mp logSc

end Arithmetic.WittVectorMethod.Loc
