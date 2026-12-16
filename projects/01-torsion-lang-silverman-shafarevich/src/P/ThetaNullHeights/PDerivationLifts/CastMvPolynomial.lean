module
public import P.ThetaNullHeights.PDerivationLifts.CharZeroPrimeCondition

@[expose] public section

noncomputable section
namespace Arithmetic.AbelianHeights.ThetaNullHeight.LiftCondition_14
open MvPolynomial Arithmetic.V.EffectiveForm


private def polynomialMvPolynomial_80 {R σ τ : Type} [CommRing R] (f : MvPolynomial σ R) (p : σ → Polynomial (MvPolynomial τ R))
    (Δ : MvPolynomial τ R) (d : ℕ) : Polynomial (MvPolynomial τ R) :=
  ∑ a ∈ f.support, Polynomial.C (C (f.coeff a)) * (∏ i ∈ a.support, p i ^ a i) *
    Polynomial.C Δ ^ (d - a.sum fun _ e => e)

private theorem evalIdentity_432 {R S σ τ : Type} [CommRing R] [CommRing S] (f : MvPolynomial σ R)
    (p : σ → Polynomial (MvPolynomial τ R)) (Δ : MvPolynomial τ R) {d : ℕ} (hd : f.totalDegree ≤ d)
    (ψ : MvPolynomial τ R →+* S) (y : S) (D : Sˣ) (hD : ψ Δ = D) :
    (polynomialMvPolynomial_80 f p Δ d).eval₂ ψ y = D ^ d * eval₂ (ψ.comp C) (fun i => (D⁻¹ : Sˣ).1 * (p i).eval₂ ψ y) f := by
  rw [polynomialMvPolynomial_80, Polynomial.eval₂_finset_sum, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hk : (a.sum fun _ e => e) ≤ d := (le_totalDegree ha).trans hd
  obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le hk
  have hu : ((D : S) * (D⁻¹ : Sˣ).1) ^ (a.sum fun _ e => e) = 1 := by rw [Units.mul_inv, one_pow]
  simp only [Polynomial.eval₂_mul, Polynomial.eval₂_finset_prod, Polynomial.eval₂_pow, Polynomial.eval₂_C, hD,
    mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, RingHom.coe_comp, Function.comp_apply]
  rw [he, Nat.add_sub_cancel_left, pow_add]
  change _ = _ * (_ * ((D⁻¹ : Sˣ).1 ^ (a.sum fun _ e => e) * _))
  linear_combination (-(ψ (C (f.coeff a)) * (∏ i ∈ a.support, (p i).eval₂ ψ y ^ a i) * (D : S) ^ e)) * hu

public theorem castMvPolynomial : CharZeroPrimeCondition_5 := by
  intro hIntermediateFieldIdentity ι α β γ K _ _ _ _ s ρ n w θ u v π p _ hp G hG
  classical
  let cast : MvPolynomial (Fin (n + 2)) ℤ →+* MvPolynomial (Fin (n + 2)) (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) :=
    MvPolynomial.map (Int.castRingHom _)
  let ConjData := π.F.map cast
  let castInProof_98 := cast π.Δ
  let polynomialMvPolynomial_102 : Option ι → Polynomial (MvPolynomial (Fin (n + 2)) (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p)) := fun o => (π.num o).map cast
  let q := polynomialMvPolynomial_80 G polynomialMvPolynomial_102 castInProof_98 G.totalDegree
  have hCastRingHomIdentity : castInProof_98 ≠ 0 := by
    intro h0
    have hc : ((π.Δ.coeff (Finsupp.single 0 π.Δ.totalDegree) : ℤ) : ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) = 0 := by
      have := congrArg (fun P : MvPolynomial (Fin (n + 2)) (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) =>
        P.coeff (Finsupp.single 0 π.Δ.totalDegree)) h0
      simp only [castInProof_98, cast, coeff_map, eq_intCast] at this
      exact this
    have hm := π.ne_zero.2.2.1
    have hmem : Finsupp.single 0 π.Δ.totalDegree ∈ π.Δ.support := mem_support_iff.mpr hm
    have hle : (π.Δ.coeff (Finsupp.single 0 π.Δ.totalDegree)).natAbs ≤ 2 ^ s :=
      (Finset.single_le_sum (f := fun a => (π.Δ.coeff a).natAbs) (fun _ _ => Nat.zero_le _) hmem).trans
        π.size.2.2.1.2
    rw [CharP.intCast_eq_zero_iff (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) p] at hc
    have := Nat.le_of_dvd (Int.natAbs_pos.mpr hm) (Int.natCast_dvd.mp hc)
    omega
  have tagInProof_11 : ConjData.Monic := π.monic.1.map cast
  have hsep : Polynomial.C castInProof_98 ∈ Ideal.span {ConjData, ConjData.derivative} := by
    have := Ideal.mem_map_of_mem (Polynomial.mapRingHom cast) π.separable
    rw [Ideal.map_span, Set.image_pair] at this
    simpa [ConjData, castInProof_98, Polynomial.derivative_map] using this
  have hint : ∀ (S : Type) [Field S] (i : MvPolynomial (Fin (n + 2)) (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) →+* S)
      (O : ValuationSubring S) (f : MvPolynomial (Fin (n + 2)) (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p)) (y : S),
      Function.Injective i → Prime f → f ∣ castInProof_98 → (∀ a, i a ∈ O ∧ (O.valuation (i a) < 1 ↔ f ∣ a)) →
        ConjData.eval₂ i y = 0 → q.eval₂ i y / i castInProof_98 ^ G.totalDegree ∈ O := by
    intro S _ i O f y hi hf hQExpansionEqPowerSeries_2 hO hMvPolynomialEqZero_3
    letI : Algebra (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) S := (i.comp C).toAlgebra
    let t : Fin (n + 2) → S := fun j => i (X j)
    have hk : (aeval t : MvPolynomial (Fin (n + 2)) (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) →ₐ[ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p] S).toRingHom = i := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp [aeval_C, RingHom.algebraMap_toAlgebra]
      · intro j; simp [t]
    have hZImpl : (aeval t : MvPolynomial (Fin (n + 2)) ℤ →ₐ[ℤ] S).toRingHom = i.comp cast := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp [cast]
      · intro j; simp [t, cast]
    have hAevalNeDiscr : aeval t π.Δ = i castInProof_98 := congrArg (fun φ : _ →+* S => φ π.Δ) hZImpl
    have hcent : InjectiveAevalCondition π O t y f := by
      refine ⟨?_, hf, hQExpansionEqPowerSeries_2, fun a => ?_, ?_⟩
      · intro a b hab
        apply hi
        simpa [← hk] using hab
      · have : aeval t a = i a := congrArg (fun φ : _ →+* S => φ a) hk
        rw [this]; exact hO a
      · rw [hZImpl, ← Polynomial.eval₂_map]; exact hMvPolynomialEqZero_3
    have hmem := hG S O t y f hcent
    have hD : i castInProof_98 ≠ 0 := fun h0 => hCastRingHomIdentity (hi (by rw [h0, map_zero]))
    have hq := evalIdentity_432 G polynomialMvPolynomial_102 castInProof_98 le_rfl i y (Units.mk0 _ hD) rfl
    have hvalImpl : aeval (encodeBound π t y) G =
        eval₂ (i.comp C) (fun o => ((Units.mk0 _ hD)⁻¹ : Sˣ).1 * (polynomialMvPolynomial_102 o).eval₂ i y) G := by
      rw [aeval_def]
      congr 1
      funext o
      simp only [encodeBound, Units.val_inv_eq_inv_val, Units.val_mk0, polynomialMvPolynomial_102, Polynomial.eval₂_map, ← hZImpl, hAevalNeDiscr]
    rw [hq, ← hvalImpl, Units.val_mk0, mul_div_cancel_left₀ _ (pow_ne_zero _ hD)]
    exact hmem
  obtain ⟨P0, hP0⟩ := hIntermediateFieldIdentity (MvPolynomial (Fin (n + 2)) (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p)) ConjData q castInProof_98 G.totalDegree tagInProof_11 hCastRingHomIdentity hsep
    (fun S _ i O f y hi hf hQExpansionEqPowerSeries_2 hO hMvPolynomialEqZero_3 => hint S i O f y hi hf hQExpansionEqPowerSeries_2 hO hMvPolynomialEqZero_3)
  refine ⟨P0.eval₂ (rename (R := ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) (some : Fin (n + 2) → Option (Fin (n + 2)))).toRingHom (X none), ?_⟩
  intro S _ _ t y D hD hMvPolynomialEqZero_3
  let ψ := (aeval t : MvPolynomial (Fin (n + 2)) (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) →ₐ[ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p] S).toRingHom
  have hZImpl : (aeval t : MvPolynomial (Fin (n + 2)) ℤ →ₐ[ℤ] S).toRingHom = ψ.comp cast := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [cast, ψ]
    · intro j; simp [cast, ψ]
  have hCast_2 : ψ castInProof_98 = D := by
    rw [show ψ castInProof_98 = (ψ.comp cast) π.Δ from rfl, ← hZImpl]; exact hD
  have hP : aeval (fun o : Option (Fin (n + 2)) => o.elim y t)
      (P0.eval₂ (rename (R := ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) (some : Fin (n + 2) → Option (Fin (n + 2)))).toRingHom (X none)) = P0.eval₂ ψ y := by
    have := Polynomial.hom_eval₂ P0 (rename (R := ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) (some : Fin (n + 2) → Option (Fin (n + 2)))).toRingHom
      (aeval (fun o : Option (Fin (n + 2)) => o.elim y t)).toRingHom (X none)
    have hc : (aeval (fun o : Option (Fin (n + 2)) => o.elim y t)).toRingHom.comp (rename (R := ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) (some : Fin (n + 2) → Option (Fin (n + 2)))).toRingHom = ψ :=
      MvPolynomial.ringHom_ext (fun c => by simp [ψ]) (fun j => by simp [ψ])
    have hx : (aeval (fun o : Option (Fin (n + 2)) => o.elim y t)).toRingHom
        (X none : MvPolynomial (Option (Fin (n + 2))) (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p)) = y := by simp
    rw [hc, hx] at this
    exact this
  have hEvalEqPolynomial_4 : ConjData.eval₂ ψ y = 0 := by rw [Polynomial.eval₂_map, ← hZImpl]; exact hMvPolynomialEqZero_3
  have key : ψ castInProof_98 ^ G.totalDegree * P0.eval₂ ψ y = ConjData.derivative.eval₂ ψ y * q.eval₂ ψ y := by
    have h1 := congrArg (fun P => P.eval₂ ψ y) (Polynomial.modByMonic_add_div (ConjData.derivative * q) ConjData)
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, hP0, hEvalEqPolynomial_4, zero_mul, add_zero, Polynomial.eval₂_pow,
      Polynomial.eval₂_C, map_pow] at h1
    exact h1
  have hq := evalIdentity_432 G polynomialMvPolynomial_102 castInProof_98 le_rfl ψ y D hCast_2
  have hderImpl : ConjData.derivative.eval₂ ψ y = π.F.derivative.eval₂ (aeval t).toRingHom y := by
    rw [Polynomial.derivative_map, Polynomial.eval₂_map, ← hZImpl]
  have hG' : eval₂ (ψ.comp C) (fun o => (D⁻¹ : Sˣ).1 * (polynomialMvPolynomial_102 o).eval₂ ψ y) G =
      aeval (fun o => D⁻¹.1 * (π.num o).eval₂ (aeval t).toRingHom y) G := by
    rw [aeval_def]
    congr 1
    · exact RingHom.ext fun c => aeval_C _ _
    · funext o; simp only [polynomialMvPolynomial_102, Polynomial.eval₂_map, ← hZImpl]
  rw [hP]
  rw [hCast_2, hq, hderImpl, hG'] at key
  apply (D.isUnit.pow G.totalDegree).mul_left_cancel
  rw [key]; ring

end Arithmetic.AbelianHeights.ThetaNullHeight.LiftCondition_14
