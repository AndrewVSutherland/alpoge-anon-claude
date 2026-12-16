module
public import P.EffectiveFaltingsCosets.TorsionFrobeniusBounds.AlgebraicIndependentIff

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open MvPolynomial Arithmetic.V.EffectiveForm

namespace GCondition
theorem zMemO_6 {L : Type} [Field L] (O : ValuationSubring L) (p : Polynomial L)
    (hp : ∀ k, p.coeff k ∈ O) (hl : p.leadingCoeff⁻¹ ∈ O) (h0 : p.leadingCoeff ≠ 0) {z : L} (hz : p.eval z = 0) : z ∈ O := by
  obtain ⟨q, hq⟩ : ∃ q : Polynomial O, q.map (algebraMap O L) = p :=
    (Polynomial.lifts_iff_coeff_lifts p).2 fun n => ⟨⟨p.coeff n, hp n⟩, rfl⟩
  have hqz : Polynomial.aeval z q = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, hq]
    exact hz
  have hint := isIntegral_leadingCoeff_smul q z hqz
  obtain ⟨w, hw⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint
  have hlc : (q.leadingCoeff : L) = p.leadingCoeff := by
    rw [← hq, Polynomial.leadingCoeff_map_of_injective Subtype.val_injective]
    rfl
  have hzeq : z = p.leadingCoeff⁻¹ * (w : L) := by
    have : (w : L) = q.leadingCoeff • z := hw
    rw [this, Algebra.smul_def]
    change z = p.leadingCoeff⁻¹ * ((q.leadingCoeff : L) * z)
    rw [hlc, ← mul_assoc, inv_mul_cancel₀ h0, one_mul]
  rw [hzeq]
  exact O.mul_mem _ _ hl w.2

theorem aevalEqEval_3 {A B σ : Type} [CommRing A] [CommRing B] (f : A →+* B) (x : σ → A)
    (p : MvPolynomial σ ℤ) : f (aeval x p) = aeval (fun i => f (x i)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

theorem exceptionalGtAlgebraMap {S : UltrafilterTendstoTendstoCharZero} (τ : S.E ≃ₐ[S.k] S.E) {m : ℕ} {e : S.E}
    (h : Exceptional m fun _ : Unit => e) : Exceptional m fun _ : Unit => τ e := by
  obtain ⟨H, hH, hb, hz⟩ := h
  refine ⟨H, hH, hb, ?_⟩
  have h1 := aevalEqEval_3 (τ : S.E →+* S.E) (fun _ : Unit => e) H
  rw [hz, map_zero] at h1
  exact h1.symm

private theorem xMemR {E : Type} [Field E] [CharZero E] {m : ℕ} {H : MvPolynomial Unit ℤ}
    (hH : H ≠ 0) (hb : Bounded m H) :
    ∃ Z : Finset E, Z.card ≤ m ∧ ∀ e : E, aeval (fun _ : Unit => e) H = 0 → e ∈ Z := by
  classical
  set p : Polynomial ℤ := MvPolynomial.pUnitAlgEquiv ℤ H with hp
  have logHeightLeFinrank : ∀ e : E, aeval (fun _ : Unit => e) H = Polynomial.aeval e p := by
    intro e
    have h : (Polynomial.aeval e).comp (MvPolynomial.pUnitAlgEquiv ℤ).toAlgHom =
        MvPolynomial.aeval (fun _ : Unit => e) :=
      MvPolynomial.algHom_ext fun _ => by simp [MvPolynomial.pUnitAlgEquiv]
    exact (AlgHom.congr_fun h H).symm
  have hp0 : p ≠ 0 := fun h => hH ((MvPolynomial.pUnitAlgEquiv ℤ).injective (by rw [map_zero]; exact h))
  have hdegImpl : p.natDegree ≤ m := by
    have hs : p = ∑ d ∈ H.support, Polynomial.C (H.coeff d) * Polynomial.X ^ (d ()) := by
      rw [hp]
      conv_lhs => rw [H.as_sum]
      rw [map_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [show MvPolynomial.pUnitAlgEquiv ℤ (MvPolynomial.monomial d (H.coeff d)) =
          MvPolynomial.eval₂ Polynomial.C (fun _ => Polynomial.X) (MvPolynomial.monomial d (H.coeff d)) from rfl,
        MvPolynomial.eval₂_monomial,
        Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fintype.prod_unique]
    rw [hs]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun d hd =>
      (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (le_trans ?_ ((MvPolynomial.le_totalDegree hd).trans hb.1))
    simp [Finsupp.sum_fintype]
  set q := p.map (Int.castRingHom E)
  have hq0Impl : q ≠ 0 := (Polynomial.map_ne_zero_iff (Int.castRingHom E).injective_int).2 hp0
  refine ⟨q.roots.toFinset, (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' q).trans
    (Polynomial.natDegree_map_le.trans hdegImpl)), fun e he => ?_⟩
  rw [Multiset.mem_toFinset, Polynomial.mem_roots hq0Impl, Polynomial.IsRoot, Polynomial.eval_map, ← algebraMap_int_eq,
    ← Polynomial.aeval_def, ← logHeightLeFinrank]
  exact he

theorem evalIdentity_266 {S : UltrafilterTendstoTendstoCharZero} {Ω : Type} [Field Ω] [Algebra S.k Ω] [Algebra S.E Ω]
    [IsScalarTower S.k S.E Ω] (P : S.G.Point Ω) {s : S.G.Point S.E} {spanUniv_3 : Fin (S.r + 1) → S.E} (hs : s.SrcCompatAevalIffTgtData spanUniv_3)
    {m : ℕ} (hysImpl : ∀ l, Exceptional m fun _ : Unit => spanUniv_3 l) (finiteIndexInProof_14 : Fin (S.r + 1))
    (R : Fin (S.r + 1) → Polynomial (MvPolynomial (Fin (S.r + 1)) ℤ)) {d : ℕ} (hd : ∀ l, (R l).natDegree ≤ d)
    (htrImpl : ∀ τ : S.E ≃ₐ[S.k] S.E, ∃ x, (P - S.const Ω (S.arithmeticActionImpl τ s)).SrcCompatAevalIffTgtData x ∧ x finiteIndexInProof_14 = 1 ∧
      ∀ l, aeval x (R l).leadingCoeff ≠ 0) :
    ∃ U : Finset (Fin (S.r + 1) → Ω), U.card ≤ m ^ (S.r + 1) * d ^ (S.r + 1) ∧
      ∀ (τ : S.E ≃ₐ[S.k] S.E) (y : Fin (S.r + 1) → Ω),
        (∀ x, (P - S.const Ω (S.arithmeticActionImpl τ s)).SrcCompatAevalIffTgtData x → x finiteIndexInProof_14 = 1 → ∀ l, (R l).eval₂ (aeval x).toRingHom (y l) = 0) →
        y ∈ U := by
  classical
  haveI : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  choose H hH0 boundedDegree_138 cardFinset using hysImpl
  choose ZsImpl hZc complexInProof_15 using fun l => xMemR (E := S.E) (hH0 l) (boundedDegree_138 l)
  choose x hx hxo hxl using htrImpl
  let Y : (Fin (S.r + 1) → S.E) → Finset (Fin (S.r + 1) → Ω) := fun z =>
    if h : ∃ τ : S.E ≃ₐ[S.k] S.E, (fun l => τ (spanUniv_3 l)) = z then
      Fintype.piFinset fun l => ((R l).map (aeval (x (Classical.choose h))).toRingHom).roots.toFinset
    else ∅
  refine ⟨(Fintype.piFinset ZsImpl).biUnion Y, Finset.card_biUnion_le.trans ?_, fun τ y oneLeExpExp => ?_⟩
  · have hY : ∀ z, (Y z).card ≤ d ^ (S.r + 1) := fun z => by
      simp only [Y]
      split_ifs with h
      · rw [Fintype.card_piFinset]
        calc ∏ l, _ ≤ ∏ _l : Fin (S.r + 1), d := Finset.prod_le_prod' fun l _ =>
              (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans
                (Polynomial.natDegree_map_le.trans (hd l)))
          _ = d ^ (S.r + 1) := by simp
      · simp
    have hZImpl : (Fintype.piFinset ZsImpl).card ≤ m ^ (S.r + 1) := by
      rw [Fintype.card_piFinset]
      calc ∏ l, (ZsImpl l).card ≤ ∏ _l : Fin (S.r + 1), m := Finset.prod_le_prod' fun l _ => hZc l
        _ = m ^ (S.r + 1) := by simp
    calc ∑ z ∈ Fintype.piFinset ZsImpl, (Y z).card ≤ ∑ _z ∈ Fintype.piFinset ZsImpl, d ^ (S.r + 1) :=
          Finset.sum_le_sum fun z _ => hY z
      _ = (Fintype.piFinset ZsImpl).card * d ^ (S.r + 1) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ m ^ (S.r + 1) * d ^ (S.r + 1) := Nat.mul_le_mul_right _ hZImpl
  · have hz : (fun l => τ (spanUniv_3 l)) ∈ Fintype.piFinset ZsImpl := Fintype.mem_piFinset.2 fun l => complexInProof_15 l _ (by
      have h1 := aevalEqEval_3 (τ : S.E →+* S.E) (fun _ : Unit => spanUniv_3 l) (H l)
      rw [cardFinset l, map_zero] at h1
      exact h1.symm)
    refine Finset.mem_biUnion.2 ⟨_, hz, ?_⟩
    have h : ∃ τ' : S.E ≃ₐ[S.k] S.E, (fun l => τ' (spanUniv_3 l)) = fun l => τ (spanUniv_3 l) := ⟨τ, rfl⟩
    simp only [Y, dif_pos h]
    have hτ' : S.arithmeticActionImpl (Classical.choose h) s = S.arithmeticActionImpl τ s := by
      have h1 : (S.arithmeticActionImpl (Classical.choose h) s).SrcCompatAevalIffTgtData fun l => (Classical.choose h) (spanUniv_3 l) :=
        S.G.pointGtHIdentityGt S.homogeneous _ hs
      rw [Classical.choose_spec h] at h1
      exact LogForms.Point.SrcCompatAevalIffTgtData.ext h1 (S.G.pointGtHIdentityGt S.homogeneous _ hs)
    rw [Fintype.mem_piFinset]
    intro l
    have hlm := Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero (aeval (x (Classical.choose h))).toRingHom
      (hxl (Classical.choose h) l)
    have hNeInProof : (R l).map (aeval (x (Classical.choose h))).toRingHom ≠ 0 := fun h0 =>
      hxl (Classical.choose h) l (by rw [h0, Polynomial.leadingCoeff_zero] at hlm; exact hlm.symm)
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hNeInProof, Polynomial.IsRoot, Polynomial.eval_map]
    have hx' := hx (Classical.choose h)
    rw [hτ'] at hx'
    exact oneLeExpExp _ hx' (hxo _) l

theorem sizeBound_6 {G : ℕ → ℕ} (hG : ValuationCondition G) {g r : ℕ} (hr : r + 1 ≤ g) :
    (G^[4] g) ^ (r + 1) * (G^[2] g) ^ (r + 1) ≤ G^[20] g := by
  set M := G^[4] g with hMdefImpl
  have hGLeM : g ≤ M := hG.bLePow 4 g
  have h2 : G^[2] g ≤ M := hG.powLeSize (by norm_num) le_rfl
  have hM : M ^ (r + 1) ≤ G M :=
    ((Nat.pow_le_pow_left (by omega : M ≤ M + 2) _).trans (Nat.pow_le_pow_right (by omega) (by omega))).trans (hG.2 M)
  have h5 : G M = G^[5] g := (Function.iterate_succ_apply' G 4 g).symm
  calc M ^ (r + 1) * (G^[2] g) ^ (r + 1) ≤ G M * G M := Nat.mul_le_mul hM ((Nat.pow_le_pow_left h2 _).trans hM)
    _ ≤ (G M + 2) ^ 2 := by nlinarith
    _ ≤ (G M + 2) ^ (G M + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G (G M) := hG.2 _
    _ = G^[6] g := by rw [h5, ← Function.iterate_succ_apply' G 5 g]
    _ ≤ G^[20] g := hG.powLeSize (by norm_num) le_rfl

end GCondition

end Corollaries.LogCotangent
