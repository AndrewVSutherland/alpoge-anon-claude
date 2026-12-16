module

public import P.EffectiveFunctionFields.BirationalPresentations.HeightTransfer
public import P.EffectiveFunctionFields.DivisorialForms.BoundedDegree
public import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply

public section

namespace Arithmetic.CurveReduction.EffectiveFormImpl
open MvPolynomial Arithmetic.V.EffectiveForm

private theorem boundedDegree {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : Bounded g P) : Bounded g' P :=
  (boundedDegree_2 σ σ g g' P 0).1 h hP

private theorem boundedDegree_7 {σ : Type} {g g' : ℕ} {q : Polynomial (MvPolynomial σ ℤ)}
    (h : g ≤ g') (hq : NatDegreeBoundedDegreeCondition g q) : NatDegreeBoundedDegreeCondition g' q :=
  ⟨hq.1.trans h, fun k => boundedDegree h (hq.2 k)⟩

private theorem boundedDegreeRename {σ τ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (f : σ → τ)
    (hP : Bounded g P) : Bounded g (rename f P) :=
  (boundedDegree_2 σ τ g g P 0).2.2.2.2.2.2.2.2.2.1 hP f

private theorem boundedDegree_5 {σ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded g P) :
    Bounded g (-P) :=
  (boundedDegree_2 σ σ g g P 0).2.2.2.2.1 hP

private theorem boundedDegree_3 {σ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : Bounded g P)
    (hQ : Bounded g' Q) : Bounded (g + g') (P * Q) :=
  (boundedDegree_2 σ σ g g' P Q).2.2.2.2.2.2.1 hP hQ

private theorem boundedDegreeMvPolynomial {σ : Type} (l : σ) : Bounded 1 (X l : MvPolynomial σ ℤ) :=
  (boundedDegree_2 σ σ 1 1 0 0).2.2.1 l

private theorem boundedDegreeMvPolynomial_3 {σ : Type} (g : ℕ) : Bounded g (0 : MvPolynomial σ ℤ) :=
  (boundedDegree_2 σ σ g g 0 0).2.1

private theorem boundedDegreeMvPolynomial_2 {σ : Type} (g : ℕ) : Bounded g (1 : MvPolynomial σ ℤ) := by
  simpa using (boundedDegree_2 σ σ g g 0 0).2.2.2.1 1 (Nat.one_le_two_pow)

private def eraseInProof_17 {ι β : Type} [DecidableEq ι] {T : Finset ι} (i : ι) (b : β) (l : T) :
    β ⊕ T.erase i :=
  if h : l.1 = i then .inl b else .inr ⟨l.1, Finset.mem_erase.2 ⟨h, l.2⟩⟩

private theorem elimIdentity_106 {ι β F : Type} [DecidableEq ι] {T : Finset ι} {i : ι}
    (b : β) (t : ι → F) (v : β → F) (hvImpl : v b = t i) :
    Sum.elim v (fun l : T.erase i => t l) ∘ eraseInProof_17 i b = fun l : T => t l := by
  funext l
  by_cases h : l.1 = i
  · simp [eraseInProof_17, h, hvImpl]
  · simp [eraseInProof_17, h]

theorem hGGErase : HeightTransferCondition := by
  intro G G' hGG' skelInProof_2 valuationCondition_92 ι F _ _ _ g T i t x _ hti hx
  have hframesInProof := iterateSuccPos G hGG'.1
  have hlt : ∀ b, b < G b := hframesInProof.1
  set w : T.erase i → F := fun l => t l
  set u : T → F := fun l => t l
  obtain ⟨μ, arithmeticEffectiveForm_60, hFinrankEqRpowInvNatCastPow, hEraseLeadNatDegreeLe, hMulLeD, -⟩ := valuationCondition_92 _ F g w (t i) hti
  obtain ⟨ν, zMod_272, hSqrtIdentity_5, hLogEqBy_103, hMulEqNNReal, -⟩ := valuationCondition_92 _ F g u x hx
  set a := ν.leadingCoeff
  have submoduleSubfield_5 : NatDegreeBoundedDegreeCondition (G g) (Polynomial.X - Polynomial.C (rename (eraseInProof_17 i ()) a)) := by
    refine ⟨by rw [Polynomial.natDegree_X_sub_C]; have := hlt g; omega, fun k => ?_⟩
    rcases k with _ | _ | k
    · simpa using boundedDegree_5 (boundedDegreeRename (eraseInProof_17 i ()) (zMod_272.2 ν.natDegree))
    · simpa using boundedDegreeMvPolynomial_2 (G g)
    · simpa [Polynomial.coeff_X, Polynomial.coeff_C] using boundedDegreeMvPolynomial_3 (G g)
  obtain ⟨χ, e, hSpanBoundEqBy, hErase_3, hAdjoinRootEqCoeff⟩ := skelInProof_2 (T.erase i) Unit (G g) (fun _ => μ)
    (Polynomial.X - Polynomial.C (rename (eraseInProof_17 i ()) a)) (by have := hlt g; simp; omega)
    (fun _ => ⟨arithmeticEffectiveForm_60, hFinrankEqRpowInvNatCastPow⟩) submoduleSubfield_5 (Polynomial.monic_X_sub_C _)
  have hEvalSubringEqZero : evalAeval w (aeval u a) χ = 0 := by
    have hs : Sum.elim (fun _ : Unit => t i) w ∘ eraseInProof_17 i () = u :=
      elimIdentity_106 () t _ rfl
    refine hAdjoinRootEqCoeff F w (fun _ => t i) _ (fun _ => hMulLeD) ?_
    simp [evalAeval, aeval_rename, hs]
  have hua : aeval u a ≠ 0 := hLogEqBy_103
  let _ : Invertible (aeval u a) := invertibleOfNonzero hua
  have hAevalIdentity_8 : PolynomialMvPolynomialCondition_19 (G (G g)) w (aeval u a)⁻¹ := by
    refine ⟨χ.reverse, ⟨(Polynomial.reverse_natDegree_le χ).trans hSpanBoundEqBy.1, fun k => ?_⟩, ⟨0, ?_⟩, ?_⟩
    · rw [Polynomial.coeff_reverse]
      exact hSpanBoundEqBy.2 _
    · simpa [Polynomial.coeff_zero_reverse, hErase_3] using pow_ne_zero e hEraseLeadNatDegreeLe
    · rw [← invOf_eq_inv]
      exact (Polynomial.eval₂_reverse_eq_zero_iff _ _ χ).2 hEvalSubringEqZero
  obtain ⟨ρ, boundedDegree_142, hNatDegreeStrictBound_2, hPowEqPowLePowOfLeOne, hρr, -⟩ := valuationCondition_92 _ F (G (G g)) w _ hAevalIdentity_8
  set h : Polynomial (MvPolynomial (Fin 2 ⊕ T.erase i) ℤ) := Polynomial.X ^ ν.natDegree +
    Polynomial.C (X (.inl 1)) * ν.eraseLead.map (rename (eraseInProof_17 i (0 : Fin 2))).toRingHom
  have liftInProof_38 : G g ≤ G (G (G g)) := (hlt _).le.trans (hlt _).le
  have hNatDegreeEqPolynomial : h.natDegree ≤ ν.natDegree := by
    refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
    refine (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_map_le.trans ?_)
    exact (Polynomial.eraseLead_natDegree_le _).trans (Nat.sub_le _ _)
  have measurableInProof_44 : h.Monic := by
    refine (Polynomial.monic_X_pow _).add_of_left (Polynomial.degree_lt_degree ?_)
    refine (Polynomial.natDegree_C_mul_le _ _).trans_lt (Polynomial.natDegree_map_le.trans_lt ?_)
    rw [Polynomial.natDegree_X_pow]
    exact (Polynomial.eraseLead_natDegree_le _).trans_lt (Nat.sub_lt hSqrtIdentity_5 one_pos)
  have coneInProof_47 : NatDegreeBoundedDegreeCondition (G (G (G g))) h := by
    refine ⟨hNatDegreeEqPolynomial.trans (zMod_272.1.trans liftInProof_38), fun k => ?_⟩
    simp only [h, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul,
      Polynomial.coeff_map, Polynomial.eraseLead_coeff, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    by_cases hk : k = ν.natDegree
    · simpa [hk] using boundedDegreeMvPolynomial_2 _
    · simp only [hk, ↓reduceIte, zero_add]
      have hle : 1 + G g ≤ G (G (G g)) := by
        have := hlt (G g)
        have := hlt (G (G g))
        omega
      have hX : Bounded 1 (X (.inl 1) : MvPolynomial (Fin 2 ⊕ T.erase i) ℤ) := boundedDegreeMvPolynomial _
      have hr := boundedDegreeRename (eraseInProof_17 i (0 : Fin 2)) (zMod_272.2 k)
      exact boundedDegree hle (boundedDegree_3 hX hr)
  obtain ⟨χ', e', hErase_4, hErase_5, hErase_6⟩ := skelInProof_2 (T.erase i) (Fin 2) (G (G (G g))) ![μ, ρ] h
    (by have := hlt (G (G g)); have := hlt (G g); have := hlt g; simp; omega)
    (by simp [Fin.forall_fin_two, hFinrankEqRpowInvNatCastPow, hNatDegreeStrictBound_2, boundedDegree_142, boundedDegree_7 liftInProof_38 arithmeticEffectiveForm_60]) coneInProof_47 measurableInProof_44
  have hxr : evalAeval w x χ' = 0 := by
    refine hErase_6 F w ![t i, (aeval u a)⁻¹] x (by simp [Fin.forall_fin_two, hMulLeD, hρr]) ?_
    have hs : Sum.elim ![t i, (aeval u a)⁻¹] w ∘ eraseInProof_17 i (0 : Fin 2) = u :=
      elimIdentity_106 0 t _ rfl
    have hc : (aeval (R := ℤ) (Sum.elim ![t i, (aeval u a)⁻¹] w)).toRingHom.comp
        (rename (R := ℤ) (eraseInProof_17 i (0 : Fin 2))).toRingHom = (aeval (R := ℤ) u).toRingHom :=
      RingHom.ext fun p => by simp [aeval_rename, hs]
    have hν := hMulEqNNReal
    rw [evalAeval, ← Polynomial.eraseLead_add_C_mul_X_pow ν] at hν
    simp only [evalAeval, h, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_C,
      Polynomial.eval₂_X_pow, Polynomial.eval₂_map, hc] at hν ⊢
    rw [eq_neg_of_add_eq_zero_left hν]
    simp [a, hua]
  refine ⟨χ', boundedDegree_7 ?_ hErase_4, ⟨χ'.natDegree, ?_⟩, hxr⟩
  · exact (hframesInProof.2.2.2.1 4 99 g g (by norm_num) le_rfl).trans (hGG'.2 g)
  · simpa [hErase_5, Fin.prod_univ_two] using pow_ne_zero e' (mul_ne_zero hEraseLeadNatDegreeLe hPowEqPowLePowOfLeOne)

end Arithmetic.CurveReduction.EffectiveFormImpl
