module
public import P.EffectiveFaltingsCosets.HypersurfaceApproximation.DerivationIdentity
import P.EffectiveFaltingsCosets.EffectiveSpecialisation.OptionElimBounded
import P.EffectiveFaltingsCosets.EffectiveSpecialisation.AevalIdentity

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.baseChangeEqAlgebraMap
open MvPolynomial Arithmetic.V.EffectiveForm

private theorem finset_sum_derivation_apply {R K κ : Type} [CommRing R] [Field K] [Algebra R K] (s : Finset κ)
    (f : κ → Derivation R K K) (x : K) : (∑ j ∈ s, f j) x = ∑ j ∈ s, f j x :=
  map_sum (AddMonoidHom.mk' (fun D : Derivation R K K => D x) fun _ _ => rfl) f s

private theorem algOfSize_2 {τ K : Type} [CommRing K] (y : τ → K) : AlgOfSize 1 y 0 :=
  ⟨X none, X_ne_zero _, boundedDegreeMvPolynomial _, by simp⟩

private theorem algOfSize_5 {τ K : Type} [CommRing K] (y : τ → K) : AlgOfSize 1 y 1 := by
  have hX : supportCoeff (X none : MvPolynomial (Option τ) ℤ) = 1 := supportCoeffLeNatAbs _ _
  have h1 : supportCoeff (1 : MvPolynomial (Option τ) ℤ) = 1 := by
    simpa using supportCoeffLeNatAbs (0 : Option τ →₀ ℕ) (1 : ℤ)
  refine ⟨X none - 1, fun h => ?_, (boundedDegreeIffTotalDegree).2 ⟨(totalDegree_sub _ _).trans ?_, ?_⟩, by simp⟩
  · have := congrArg (eval fun _ => (0 : ℤ)) h
    simp at this
  · simp
  · rw [sub_eq_add_neg]
    refine (supportCoeffBound_3 _ _).trans ?_
    rw [supportCoeffIdentity, hX, h1]
    norm_num

theorem algOfSizeGt {G : ℕ → ℕ} (hG : ValuationCondition G) (hT : BallEtaleSizedIteratesData G) (S : UltrafilterTendstoTendstoCharZero) {g : ℕ} {θ : S.k}
    (hS : S.GenCardCondition g θ) {Ω : Type} [Field Ω] [CharZero Ω] [Algebra S.k Ω] [Algebra S.E Ω]
    [IsScalarTower S.k S.E Ω] {P : S.G.Point Ω} {o : Fin (S.r + 1)} {ξ : Fin (S.r + 1) → Ω}
    {C : IntermediateField S.E Ω} (Γ : S.CharZeroPointLamGData g θ P o ξ C) {n : ℕ} (D : Fin n → Derivation S.E Ω Ω)
    (σ : Fin n → Fin S.ω.g) (hvalImpl : ∀ i j, S.homogeneousRestrictScalars (D i) P (σ j) = if i = j then 1 else 0)
    (hValuationEqOne : ∀ i j, D i (algebraMap C Ω (Γ.u j)) = 0)
    (hspanImpl : ∀ D' : Derivation S.E Ω Ω, (∀ j, D' (algebraMap C Ω (Γ.u j)) = 0) →
      D' = ∑ s, S.homogeneousRestrictScalars D' P (σ s) • D s) (i : Fin n) (l : Fin (S.r + 1)) :
    AlgOfSize (G^[3] g) (Sum.elim (fun j => algebraMap C Ω (Γ.u j)) fun t : Γ.T => ξ t) (D i (ξ l)) := by
  classical
  have : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  obtain ⟨_, hD, -⟩ := hS
  obtain ⟨-, toSInProof, -, -, -, -, -, ofSymmApply, -⟩ := hT.1
  set y : Fin Γ.a ⊕ Γ.T → Ω := Sum.elim (fun j => algebraMap C Ω (Γ.u j)) fun t : Γ.T => ξ t
  let E : FieldCharZeroCharZeroQuotData := { K := Ω, τ := Fin Γ.a ⊕ Γ.T, y := y, indep := Γ.basis.1 }
  have hDerivativeIdentity_2 : ∀ b, b ≤ G b := fun b => le_trans (by omega) (le_trans (Nat.le_self_pow (by omega) (b + 2)) (hG.2 b))
  have hrgImpl : S.r + 1 ≤ g := hD.2.2.2.1
  have hTr : Fintype.card Γ.T ≤ S.r + 1 := by
    rw [Fintype.card_coe]
    simpa using Finset.card_le_univ Γ.T
  have hcard : Fintype.card (Fin Γ.a ⊕ Γ.T) ≤ g := by
    have h1 := Γ.card
    rw [Fintype.card_sum, Fintype.card_fin]
    omega
  have hg1 : 1 ≤ g := by omega
  have hθ : AlgOfSize g y (algebraMap S.k Ω θ) := by
    obtain ⟨μ, hμ0, arithmeticEffectiveForm_60, hHbasis_15⟩ := hD.2.1
    refine ⟨rename (fun _ => none) μ, fun h0 => hμ0 ?_, arithmeticEffectiveForm_60.rename _, ?_⟩
    · exact rename_injective _ (fun _ _ _ => rfl) (h0.trans (map_zero _).symm)
    · rw [aeval_rename]
      have h := comp_aeval_apply (f := fun _ : Unit => θ) (algebraMap S.k Ω).toIntAlgHom μ
      rw [hHbasis_15, map_zero] at h
      exact h.symm
  have : Algebra.IsAlgebraic S.k S.E := IsAlgClosure.isAlgebraic
  have : Algebra.IsAlgebraic ℚ S.E := Algebra.IsAlgebraic.trans ℚ S.k S.E
  have hAlgebraMapEqBy_18 : ∀ f : S.E, IsAlgebraic ℚ (algebraMap S.E Ω f) := fun f =>
    (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) f).algebraMap
  have hb : ∀ t : Γ.T, ∃ v : Derivation S.E Ω Ω,
      ∀ s, v (y s) = Sum.elim (fun _ => (0 : Ω)) (fun t' : Γ.T => if t' = t then 1 else 0) s := by
    intro t
    obtain ⟨D₀, hFactorialIdentity⟩ := FiniteOfAlgebraicIndependentOreTheory.existsDerivation_2 (E := ℚ) (C := Ω) (K := Ω) Γ.basis.1
      (Sum.elim (fun _ => (0 : Ω)) fun t' : Γ.T => if t' = t then 1 else 0)
    obtain ⟨v, hvImpl⟩ := FiniteOfAlgebraicIndependentOreTheory.existsHeightOneSpectrumAsIdeal (E := ℚ) (C := S.E) (K := Ω) D₀ fun f =>
      FiniteOfAlgebraicIndependentOreTheory.valueEqZero_50 D₀ (hAlgebraMapEqBy_18 f)
    exact ⟨v, fun s => (hvImpl _).trans (hFactorialIdentity s)⟩
  choose b hb using hb
  have hbu : ∀ t j, b t (algebraMap C Ω (Γ.u j)) = 0 := fun t j => hb t (Sum.inl j)
  have hKaehlerDifferentialIdentity_4 : ∀ t t' : Γ.T, b t (ξ t') = if t' = t then 1 else 0 := fun t t' => hb t (Sum.inr t')
  have hFderivIdentity_2 : ∀ (t : Γ.T) (l : Fin (S.r + 1)), AlgOfSize (G g) y (b t (ξ l)) := by
    intro t l
    refine ofSymmApply E g ((b t).restrictScalars ℚ) (ξ l) ⟨hcard, hcard, fun s => ?_⟩ (Γ.size l)
    change AlgOfSize g y (b t (y s))
    rw [hb t s]
    rcases s with j | t'
    · exact (algOfSize_2 y).mono hg1
    · simp only [Sum.elim_inr]
      split_ifs
      · exact (algOfSize_5 y).mono hg1
      · exact (algOfSize_2 y).mono hg1
  have hexpImpl : ∀ D' : Derivation S.E Ω Ω, (∀ j, D' (algebraMap C Ω (Γ.u j)) = 0) →
      ∀ x, D' x = ∑ t : Γ.T, D' (ξ t) * b t x := by
    intro D' hD' x
    let D'' : Derivation S.E Ω Ω := D' - ∑ t : Γ.T, D' (ξ t) • b t
    have hD'' : ∀ z, D'' z = D' z - ∑ t : Γ.T, D' (ξ t) * b t z := fun z => by
      simp only [D'', Derivation.sub_apply, finset_sum_derivation_apply, Derivation.smul_apply, smul_eq_mul]
    have h0 : D'' x = 0 := by
      refine FiniteOfAlgebraicIndependentOreTheory.valueEqZero_34 (D''.restrictScalars ℚ) (S := Set.range y) ?_
        (Γ.basis.isAlgebraic_field.isAlgebraic x)
      rintro _ ⟨j | t', rfl⟩
      · change D'' (algebraMap C Ω (Γ.u j)) = 0
        rw [hD'', hD' j, Finset.sum_eq_zero fun t _ => by rw [hbu t j, mul_zero], sub_zero]
      · change D'' (ξ t') = 0
        rw [hD'', Finset.sum_eq_single t' (fun t _ ht => by rw [hKaehlerDifferentialIdentity_4 t t', if_neg (Ne.symm ht), mul_zero])
          (by simp), hKaehlerDifferentialIdentity_4, if_pos rfl, mul_one, sub_self]
    rw [hD''] at h0
    exact sub_eq_zero.1 h0
  have hElimGtIdentity : ∀ (D' : Derivation S.E Ω Ω) a, S.homogeneousRestrictScalars D' P a = ∑ l, aeval ξ (S.ω.c a o l) * D' (ξ l) :=
    fun D' a => aevalIdentity_170 S Γ.mvPolynomialInProof_35 Γ.hasImpl D' a
  let M : Matrix (Fin n) Γ.T Ω := fun s t => S.homogeneousRestrictScalars (b t) P (σ s)
  let N : Matrix Γ.T (Fin n) Ω := fun t i => D i (ξ t)
  have hNM : N * M = 1 := by
    ext t' t
    rw [Matrix.mul_apply, Matrix.one_apply]
    have h := DFunLike.congr_fun (hspanImpl (b t) (hbu t)) (ξ t')
    rw [finset_sum_derivation_apply, hKaehlerDifferentialIdentity_4] at h
    simp only [Derivation.smul_apply, smul_eq_mul] at h
    simp only [N, M]
    rw [h]
    exact Finset.sum_congr rfl fun s _ => mul_comm _ _
  have hMN : M * N = 1 := by
    ext s i'
    have h1 : (if s = i' then (1 : Ω) else 0) = S.homogeneousRestrictScalars (D i') P (σ s) := by
      rw [hvalImpl i' s]
      by_cases h : s = i'
      · subst h
        simp
      · simp [h, Ne.symm h]
    rw [Matrix.mul_apply, Matrix.one_apply, h1]
    simp only [M, N, hElimGtIdentity, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hexpImpl (D i') (hValuationEqOne i') (ξ l), Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ => by ring
  have hcardTImpl : Fintype.card Γ.T = n := by
    let f : (Γ.T → Ω) ≃ₗ[Ω] (Fin n → Ω) := LinearEquiv.ofLinear (Matrix.mulVecLin M) (Matrix.mulVecLin N)
      (by rw [← Matrix.mulVecLin_mul, hMN, Matrix.mulVecLin_one])
      (by rw [← Matrix.mulVecLin_mul, hNM, Matrix.mulVecLin_one])
    simpa using f.finrank_eq
  have hn : n ≤ g := by omega
  let e : Fin n ≃ Γ.T := (Fintype.equivFinOfCardEq hcardTImpl).symm
  let M' : Matrix (Fin n) (Fin n) Ω := M.submatrix id e
  have hLeTransIdentity_35 : M' * N.submatrix e id = 1 := by
    rw [Matrix.submatrix_mul_equiv, hMN, Matrix.submatrix_id_id]
  have hdetImpl : M'.det ≠ 0 := Matrix.det_ne_zero_of_right_inverse hLeTransIdentity_35
  have hN : ∀ t, N t i = (M'.det)⁻¹ * (M'.updateRow i (Pi.single (e.symm t) 1)).det := by
    intro t
    have h1 : N t i = (N.submatrix e id) (e.symm t) i := by simp
    rw [h1, ← Matrix.inv_eq_right_inv hLeTransIdentity_35, Matrix.inv_def, Matrix.smul_apply, Matrix.adjugate_apply,
      Ring.inverse_eq_inv, smul_eq_mul]
  choose q hq hqc using fun s l => hD.2.2.2.2.2.2.2 (σ s) o l
  let elimAlgebraMap_9 : Option (Fin (S.r + 1)) → Ω := fun o' => o'.elim (algebraMap S.k Ω θ) ξ
  have hc : ∀ s l, aeval ξ (S.ω.c (σ s) o l) = aeval elimAlgebraMap_9 (q s l) := fun s l => by
    rw [GeneratedCotangent.aevalIdentity_48 θ (q s l) elimAlgebraMap_9 rfl, hqc s l]
    rfl
  let w : Option (Fin (S.r + 1)) ⊕ (Γ.T × Fin (S.r + 1)) → Ω := Sum.elim elimAlgebraMap_9 fun p => b p.1 (ξ p.2)
  let A : Matrix (Fin n) (Fin n) (MvPolynomial (Option (Fin (S.r + 1)) ⊕ (Γ.T × Fin (S.r + 1))) ℤ) :=
    fun s s' => ∑ l, rename Sum.inl (q s l) * X (Sum.inr (e s', l))
  have hA : A.map (aeval w) = M' := by
    ext s s'
    change aeval w (A s s') = S.homogeneousRestrictScalars (b (e s')) P (σ s)
    rw [hElimGtIdentity]
    simp only [A, map_sum, map_mul, aeval_rename, aeval_X]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hc s l]
    rfl
  have hAb : ∀ s s', Bounded (2 * g + 1) (A s s') := by
    intro s s'
    have h := Bounded.mprInProof Finset.univ (fun l => rename Sum.inl (q s l) *
      (X (Sum.inr (e s', l)) : MvPolynomial (Option (Fin (S.r + 1)) ⊕ (Γ.T × Fin (S.r + 1))) ℤ))
      (fun l _ => ((hq s l).rename Sum.inl).mul (boundedDegreeMvPolynomial _))
    refine h.mono ?_
    rw [Finset.card_univ, Fintype.card_fin]
    omega
  have hStarRingEndIdentity_4 : ∀ B : Matrix (Fin n) (Fin n) (MvPolynomial (Option (Fin (S.r + 1)) ⊕ (Γ.T × Fin (S.r + 1))) ℤ),
      (∀ s s', Bounded (2 * g + 1) (B s s')) → Bounded (G g) B.det := by
    intro B hB
    refine (Bounded.det B hB).mono ?_
    rw [Fintype.card_fin]
    calc n * (2 * g + 1 + n) ≤ (g + 2) * (3 * (g + 2)) := Nat.mul_le_mul (by omega) (by omega)
      _ = 3 * (g + 2) ^ 2 := by ring
      _ ≤ (g + 2) * (g + 2) ^ 2 := Nat.mul_le_mul_right _ (by omega)
      _ = (g + 2) ^ 3 := by ring
      _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ G g := hG.2 g
  have hmapImpl : ∀ B : Matrix (Fin n) (Fin n) (MvPolynomial (Option (Fin (S.r + 1)) ⊕ (Γ.T × Fin (S.r + 1))) ℤ),
      aeval w B.det = (B.map (aeval w)).det := fun B => RingHom.map_det (aeval w).toRingHom B
  have hLogBound_45 : ∀ t, QuotOfSize (G g) w (N t i) := by
    intro t
    let B := A.updateRow i (Pi.single (e.symm t) 1)
    have hB : B.map (aeval w) = M'.updateRow i (Pi.single (e.symm t) 1) := by
      ext s s'
      simp only [B, Matrix.map_apply, Matrix.updateRow_apply]
      split_ifs
      · rw [Pi.single_apply, Pi.single_apply]
        split_ifs <;> simp
      · exact congrFun (congrFun hA s) s'
    have hBBound_6 : ∀ s s', Bounded (2 * g + 1) (B s s') := by
      intro s s'
      simp only [B, Matrix.updateRow_apply]
      split_ifs
      · rw [Pi.single_apply]
        split_ifs
        · exact boundedDegreeMvPolynomial_2 _
        · exact boundedDegreeMvPolynomial_3 _
      · exact hAb s s'
    refine ⟨B.det, A.det, hStarRingEndIdentity_4 B hBBound_6, hStarRingEndIdentity_4 A hAb, ?_, ?_⟩
    · rw [hmapImpl, hA]
      exact hdetImpl
    · rw [hmapImpl, hmapImpl, hA, hB, hN t, mul_inv_cancel_left₀ hdetImpl]
  have hw : ∀ v, AlgOfSize (G g) y (w v) := by
    rintro ((_ | l) | ⟨t, l⟩)
    · exact hθ.mono (hDerivativeIdentity_2 g)
    · exact (Γ.size l).mono (hDerivativeIdentity_2 g)
    · exact hFderivIdentity_2 t l
  have hNsImpl : ∀ t, AlgOfSize (G (G g)) y (N t i) := fun t => (toSInProof E (G g) _).1 w (N t i) hw (hLogBound_45 t)
  have hDInProof_4 : g ≤ G (G g) := (hDerivativeIdentity_2 g).trans (hDerivativeIdentity_2 (G g))
  show AlgOfSize (G (G (G g))) y (D i (ξ l))
  refine ofSymmApply E (G (G g)) ((D i).restrictScalars ℚ) (ξ l) ⟨hcard.trans hDInProof_4, hcard.trans hDInProof_4, fun v => ?_⟩
    ((Γ.size l).mono hDInProof_4)
  rcases v with j | t
  · change AlgOfSize (G (G g)) y (D i (algebraMap C Ω (Γ.u j)))
    rw [hValuationEqOne i j]
    exact (algOfSize_2 y).mono (hg1.trans hDInProof_4)
  · exact hNsImpl t

end Corollaries.LogCotangent.baseChangeEqAlgebraMap
