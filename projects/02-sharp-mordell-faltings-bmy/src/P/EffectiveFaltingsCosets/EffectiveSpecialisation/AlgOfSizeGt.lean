module
public import P.EffectiveFaltingsCosets.HypersurfaceApproximation.CorollariesLogCotangentCondition
public import P.EffectiveFaltingsCosets.GenericPointSpecialisation.CoeffConditionMemSubmodule
import P.EffectiveFaltingsCosets.EffectiveSpecialisation.OptionElimBounded
import P.EffectiveFaltingsCosets.EffectiveSpecialisation.AevalIdentity

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
namespace ValuationConditionGCondition
open MvPolynomial Arithmetic.V.EffectiveForm

theorem mulLePow_3 {G : ℕ → ℕ} (hG : ValuationCondition G) (b : ℕ) : b ≤ G b :=
  le_trans (by omega) (le_trans (Nat.le_self_pow (by omega) (b + 2)) (hG.2 b))

theorem powBoundInProof_6 {G : ℕ → ℕ} (hG : ValuationCondition G) {i j : ℕ} (hij : i ≤ j) (b : ℕ) : G^[i] b ≤ G^[j] b := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [add_comm, Function.iterate_add_apply]
  exact Function.id_le_iterate_of_id_le (mulLePow_3 hG) d _

theorem addBound_165 {G : ℕ → ℕ} (hG : ValuationCondition G) (b : ℕ) : 2 * b + 2 ≤ G b := by
  have h1 : 2 * b + 2 ≤ (b + 2) ^ 2 := by nlinarith
  exact h1.trans ((Nat.pow_le_pow_right (by omega) (by omega : 2 ≤ b + 2)).trans (hG.2 b))

private theorem mulIdentity_82 {R K κ : Type} [CommRing R] [Field K] [Algebra R K] (s : Finset κ)
    (f : κ → Derivation R K K) (x : K) : (∑ j ∈ s, f j) x = ∑ j ∈ s, f j x :=
  map_sum (AddMonoidHom.mk' (fun D : Derivation R K K => D x) fun _ _ => rfl) f s

private theorem valueEqRepr {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}
    {ω : LogForms ρ} {K : Type} [Field K] [Algebra k K] {o : Fin (r + 1)} {ξ : Fin (r + 1) → K}
    (Φ : ω.DerivDerivationVolumeMinorData o ξ) (D : Derivation k K K) (a : Fin ω.g) :
    ω.value a o ξ D = ∑ j, Φ.D.repr D j * algebraMap k K (Φ.e j a) := by
  have hD : ∀ y, D y = ∑ j, Φ.D.repr D j * Φ.D j y := fun y => by
    conv_lhs => rw [← Φ.D.sum_repr D]
    simp only [mulIdentity_82, Derivation.smul_apply, smul_eq_mul]
  simp only [← Φ.integrableEqExp, LogForms.value, hD, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring

private theorem algOfSize_5 {τ K : Type} [CommRing K] (y : τ → K) : AlgOfSize 2 y 1 := by
  refine ⟨X none - 1, fun h => ?_, (boundedDegreeMvPolynomial _).intermediateFieldGt (boundedDegreeMvPolynomial_2 1), by simp⟩
  have := congrArg (eval fun _ => (0 : ℤ)) h
  simp at this

private theorem algOfSize_2 {τ K : Type} [CommRing K] (y : τ → K) : AlgOfSize 1 y 0 :=
  ⟨X none, X_ne_zero _, boundedDegreeMvPolynomial _, by simp⟩

theorem algOfSizeGt {G : ℕ → ℕ} (hG : ValuationCondition G) (hL : SizeCalculus.ModelCondition G) {g m : ℕ} {k : Type} [Field k] [NumberField k]
    {θ : k} {r : ℕ} {ι : Type} [Fintype ι] {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : LogForms ρ}
    (hD : IntermediateFieldAdjoinCondition_2 g θ ρ ω) {K : Type} [Field K] [CharZero K] [Algebra k K] {o : Fin (r + 1)}
    {ξ : Fin (r + 1) → K} (Φ : ω.DerivDerivationVolumeMinorData o ξ) {a : Fin Φ.n → Fin ω.g}
    (ha : ∀ i j, Φ.e i (a j) = if i = j then 1 else 0) {T : Finset (Fin (r + 1))}
    (hT : IsTranscendenceBasis ℚ (fun t : T => ξ t)) (hm : g ≤ m) (hξ : ∀ l, AlgOfSize m (fun t : T => ξ t) (ξ l))
    (i : Fin Φ.n) (l : Fin (r + 1)) : AlgOfSize (G^[10] m) (fun t : T => ξ t) (Φ.D i (ξ l)) := by
  classical
  obtain ⟨phiInProof_4, toSInProof, -, -, -, -, -, ofSymmApply, -⟩ := hL
  set y : T → K := fun t => ξ t with hy
  let E : FieldCharZeroCharZeroQuotData := { K := K, τ := T, y := y, indep := hT.1 }
  have hupImpl : ∀ {i j : ℕ} {x : K}, i ≤ j → AlgOfSize (G^[i] m) y x → AlgOfSize (G^[j] m) y x :=
    fun hij h => h.mono (powBoundInProof_6 hG hij m)
  have hstepImpl : ∀ {i : ℕ} {x : K}, AlgOfSize (G (G^[i] m)) y x → AlgOfSize (G^[i + 1] m) y x := fun h => by
    rwa [Function.iterate_succ_apply']
  have hrgImpl : r + 1 ≤ g := hD.2.2.2.1
  have hcardTImpl : Fintype.card T ≤ m := by
    have := Finset.card_le_univ T
    simp only [Fintype.card_fin] at this
    rw [Fintype.card_coe]
    omega
  have realInProof_59 : ∀ i, m ≤ G^[i] m := fun i => Function.id_le_iterate_of_id_le (mulLePow_3 hG) i m
  have h2 : 2 ≤ G m := le_trans (by omega) (addBound_165 hG m)
  have hθ : AlgOfSize g y (algebraMap k K θ) := by
    obtain ⟨μ, hμ0, arithmeticEffectiveForm_60, hHbasis_15⟩ := hD.2.1
    refine ⟨rename (fun _ => none) μ, fun h0 => hμ0 ?_, arithmeticEffectiveForm_60.rename _, ?_⟩
    · exact rename_injective _ (fun _ _ _ => rfl) (h0.trans (map_zero _).symm)
    · rw [aeval_rename]
      have h := comp_aeval_apply (f := fun _ : Unit => θ) (algebraMap k K).toIntAlgHom μ
      rw [hHbasis_15, map_zero] at h
      exact h.symm
  obtain ⟨b, hb⟩ := FiniteOfAlgebraicIndependentOreTheory.matrixIdentity_42 (E := ℚ) (C := K) (K := K) hT
  have hexpImpl : ∀ (D : Derivation ℚ K K) x, D x = ∑ t, D (y t) * b t x := by
    intro D x
    have hr : ∀ s, b.repr D s = D (y s) := by
      intro s
      have h := congrArg (fun D' : Derivation ℚ K K => D' (y s)) (b.sum_repr D)
      simp only [mulIdentity_82, Derivation.smul_apply, smul_eq_mul, hb, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, if_true] at h
      exact h
    conv_lhs => rw [← b.sum_repr D]
    simp only [mulIdentity_82, Derivation.smul_apply, smul_eq_mul, hr]
  have hFderivIdentity_2 : ∀ t l, AlgOfSize (G^[2] m) y (b t (ξ l)) := by
    intro t l
    refine hstepImpl (ofSymmApply E (G m) (b t) (ξ l) ⟨(hcardTImpl.trans (realInProof_59 1)), (hcardTImpl.trans (realInProof_59 1)), fun s => ?_⟩
      ((hξ l).mono (realInProof_59 1)))
    change AlgOfSize (G m) y (b t (y s))
    rw [hb]
    split_ifs
    · exact (algOfSize_5 y).mono h2
    · exact (algOfSize_2 y).mono (by omega)
  let M : Matrix (Fin Φ.n) T K := fun j t => ω.value (a j) o ξ (b t)
  have hM : ∀ j t, AlgOfSize (G^[3] m) y (M j t) := by
    intro j t
    choose q hq hqc using fun l => hD.2.2.2.2.2.2.2 (a j) o l
    let elimAlgebraMap_9 : Option (Fin (r + 1)) → K := fun o' => o'.elim (algebraMap k K θ) ξ
    have hc : ∀ l, aeval ξ (ω.c (a j) o l) = aeval elimAlgebraMap_9 (q l) := fun l => by
      rw [GeneratedCotangent.aevalIdentity_48 θ (q l) elimAlgebraMap_9 rfl, hqc l]
      rfl
    let w : Option (Fin (r + 1)) ⊕ Fin (r + 1) → K := Sum.elim elimAlgebraMap_9 fun l => b t (ξ l)
    let P : MvPolynomial (Option (Fin (r + 1)) ⊕ Fin (r + 1)) ℤ := ∑ l, rename Sum.inl (q l) * X (Sum.inr l)
    have hP : Bounded (G^[2] m) P := by
      have h := Bounded.mprInProof Finset.univ (fun l => rename Sum.inl (q l) *
        (X (Sum.inr l) : MvPolynomial (Option (Fin (r + 1)) ⊕ Fin (r + 1)) ℤ))
        (fun l _ => ((hq l).rename Sum.inl).mul (boundedDegreeMvPolynomial _))
      refine h.mono ?_
      rw [Finset.card_univ, Fintype.card_fin]
      have hG1Impl : G m ≤ G^[2] m := by simpa using powBoundInProof_6 hG (by omega : 1 ≤ 2) m
      have := addBound_165 hG m
      omega
    have hx : M j t = aeval w P := by
      simp only [M, P, LogForms.value, map_sum, map_mul, aeval_rename, aeval_X, Sum.elim_inr]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [hc l]
      rfl
    refine hstepImpl ((toSInProof E (G^[2] m) _).1 w (M j t) (fun v => ?_)
      ⟨P, 1, hP, boundedDegreeMvPolynomial_2 _, by simp, by rw [map_one, one_mul, hx]⟩)
    rcases v with (_ | l) | l
    · exact hθ.mono (hm.trans (realInProof_59 2))
    · exact (hξ l).mono (realInProof_59 2)
    · exact hFderivIdentity_2 t l
  let N : Matrix T (Fin Φ.n) K := fun t i => Φ.D i (ξ t)
  have hvalImpl : ∀ (D : Derivation k K K) j, ω.value (a j) o ξ D = ∑ t, M j t * D (y t) := by
    intro D j
    have hx : ∀ x, D x = ∑ t, D (y t) * b t x := fun x => hexpImpl (D.restrictScalars ℚ) x
    calc ω.value (a j) o ξ D = ∑ l', aeval ξ (ω.c (a j) o l') * ∑ t, D (y t) * b t (ξ l') :=
          Finset.sum_congr rfl fun l' _ => by rw [hx (ξ l')]
      _ = ∑ t, M j t * D (y t) := by
          simp only [M, LogForms.value, Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun l' _ => by ring
  have hMN : M * N = 1 := by
    ext j i'
    rw [Matrix.mul_apply, Matrix.one_apply]
    have h := hvalImpl (Φ.D i') j
    rw [Φ.integrableEqExp, ha] at h
    rw [← h]
    by_cases hij : i' = j
    · subst hij
      simp
    · simp [hij, Ne.symm hij]
  have hNM : N * M = 1 := by
    ext s t
    rw [Matrix.mul_apply, Matrix.one_apply]
    obtain ⟨v, hvImpl⟩ := FiniteOfAlgebraicIndependentOreTheory.existsHeightOneSpectrumAsIdeal (E := ℚ) (C := k) (K := K) (b t) fun f =>
      FiniteOfAlgebraicIndependentOreTheory.valueEqZero_50 (b t) (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) f).algebraMap
    have hvb : (⇑v : K → K) = ⇑(b t) := funext hvImpl
    have hrep : ∀ j, Φ.D.repr v j = M j t := by
      intro j
      have h := valueEqRepr Φ v (a j)
      simp only [ha, apply_ite, map_one, map_zero, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, if_true] at h
      rw [← h]
      change ω.value (a j) o ξ v = ω.value (a j) o ξ (b t)
      rw [hvb]
    have hvx : v (ξ s) = ∑ j, M j t * Φ.D j (ξ s) := by
      conv_lhs => rw [← Φ.D.sum_repr v]
      simp only [mulIdentity_82, Derivation.smul_apply, smul_eq_mul, hrep]
    rw [hvImpl] at hvx
    change b t (y s) = _ at hvx
    rw [hb] at hvx
    simp only [N]
    rw [show (∑ j, Φ.D j (ξ s) * M j t) = ∑ j, M j t * Φ.D j (ξ s) from
      Finset.sum_congr rfl fun j _ => mul_comm _ _, ← hvx]
    by_cases hst : s = t
    · subst hst
      simp
    · simp [hst, Ne.symm hst]
  have hcard : Fintype.card T = Φ.n := by
    let f : (T → K) ≃ₗ[K] (Fin Φ.n → K) := LinearEquiv.ofLinear (Matrix.mulVecLin M) (Matrix.mulVecLin N)
      (by rw [← Matrix.mulVecLin_mul, hMN, Matrix.mulVecLin_one]) (by rw [← Matrix.mulVecLin_mul, hNM, Matrix.mulVecLin_one])
    simpa using f.finrank_eq
  let e : Fin Φ.n ≃ T := (Fintype.equivFinOfCardEq hcard).symm
  let M' : Matrix (Fin Φ.n) (Fin Φ.n) K := M.submatrix id e
  have hLeTransIdentity_35 : M' * N.submatrix e id = 1 := by
    rw [Matrix.submatrix_mul_equiv, hMN, Matrix.submatrix_id_id]
  have hdetImpl : M'.det ≠ 0 := Matrix.det_ne_zero_of_right_inverse hLeTransIdentity_35
  have hN : ∀ t, N t i = (M'.det)⁻¹ * (M'.updateRow i (Pi.single (e.symm t) 1)).det := by
    intro t
    have h1 : N t i = (N.submatrix e id) (e.symm t) i := by simp
    rw [h1, ← Matrix.inv_eq_right_inv hLeTransIdentity_35, Matrix.inv_def, Matrix.smul_apply, Matrix.adjugate_apply,
      Ring.inverse_eq_inv, smul_eq_mul]
  have hCardEqCardLeUniv_3 : Fintype.card (Fin Φ.n) ≤ G^[3] m := by
    rw [Fintype.card_fin, ← hcard]
    exact hcardTImpl.trans (realInProof_59 3)
  have h3 : 2 ≤ G^[3] m := h2.trans (by simpa using powBoundInProof_6 hG (by omega : 1 ≤ 3) m)
  have hM' : ∀ (A : Matrix (Fin Φ.n) (Fin Φ.n) K), (∀ j j', A j j' = M' j j' ∨ A j j' = 0 ∨ A j j' = 1) →
      AlgOfSize (G^[4] m) y A.det := by
    intro A hA
    refine hstepImpl ((toSInProof E (G^[3] m) (Fin Φ.n)).2 A hCardEqCardLeUniv_3 fun j j' => ?_)
    rcases hA j j' with h | h | h <;> rw [h]
    · exact hM j (e j')
    · exact (algOfSize_2 y).mono (by omega)
    · exact (algOfSize_5 y).mono h3
  have hAlgOfSizeEqBy_19 : ∀ t, AlgOfSize (G^[6] m) y (N t i) := by
    intro t
    rw [hN t]
    have hd := hM' M' fun j j' => Or.inl rfl
    have hu := hM' (M'.updateRow i (Pi.single (e.symm t) 1)) fun j j' => by
      rw [Matrix.updateRow_apply]
      split_ifs
      · rw [Pi.single_apply]
        split_ifs
        · exact Or.inr (Or.inr rfl)
        · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
    have hinv := hstepImpl (phiInProof_4 E (G^[4] m) _ _ hd hd).2.2.2.1
    exact hstepImpl (phiInProof_4 E (G^[5] m) _ _ hinv (hupImpl (by omega) hu)).2.1
  refine hupImpl (by omega : 7 ≤ 10) (hstepImpl (ofSymmApply E (G^[6] m) ((Φ.D i).restrictScalars ℚ) (ξ l)
    ⟨hcardTImpl.trans (realInProof_59 6), hcardTImpl.trans (realInProof_59 6), fun s => hAlgOfSizeEqBy_19 s⟩ ((hξ l).mono (realInProof_59 6))))

end ValuationConditionGCondition
end Corollaries.LogCotangent
