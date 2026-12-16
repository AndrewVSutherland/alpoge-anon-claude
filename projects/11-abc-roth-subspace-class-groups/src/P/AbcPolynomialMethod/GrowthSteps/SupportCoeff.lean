import P.AbcPolynomialMethod.GrowthSteps.SizedFibreCondition

noncomputable section

namespace ExplicitBounds.WittVectorMonotoneTheory
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

private theorem coeffIdentity_244 {p : ℕ} [Fact p.Prime] {K ζ : Type} [Field K] [CharP K p]
    {n k : ℕ} {R : SharpInequalityReduction.ExplicitBoundsCarrier_2 K n ζ} {R' : SharpInequalityReduction.ExplicitBoundsCarrier_2 K n (Option ζ)}
    (logHeightLeFinrank : ∀ (S : Type) [Field S] [Algebra K S] (x : Pt p (Option ζ) S) (y : Pt p ζ S),
      (x none).coeff 0 ≠ 0 → (∀ w, x (some w) = x none * y w) →
        ev K _ x R' = ((x none).coeff 0 ^ p ^ (n - 1)) ^ (n * k) * ev K _ y R)
    {A : Type} [CommRing A] [IsDomain A] [Algebra K A] (x : Pt p (Option ζ) A) (y : Pt p ζ A)
    (h0 : (x none).coeff 0 ≠ 0) (hx : ∀ w, x (some w) = x none * y w) :
    ev K _ x R' = ((x none).coeff 0 ^ p ^ (n - 1)) ^ (n * k) * ev K _ y R := by
  let φ : A →ₐ[K] FractionRing A := IsScalarTower.toAlgHom K A (FractionRing A)
  have hφ : Function.Injective φ := IsFractionRing.injective A (FractionRing A)
  have hc : ((Pt.map (φ : A →+* FractionRing A) x) none).coeff 0 = φ ((x none).coeff 0) :=
    WittVector.map_coeff _ _ _
  apply hφ
  rw [subfieldIdentity, logHeightLeFinrank, hc, map_mul, map_pow, map_pow, subfieldIdentity]
  · rwa [hc, map_ne_zero_iff _ hφ]
  · intro w
    simp only [Pt.map, hx, map_mul]

theorem supportCoeff_9 (hGGIndepHspanHsize : SharpInequalityReduction.PrimeCharPCondition_47) : PrimeCharPCondition_52 := by
  intro p _ K ζ _ _ _ n k R hn hR
  obtain ⟨R', hdegImpl, -, logHeightLeFinrank⟩ := (hGGIndepHspanHsize p K n).2.2.2.2 k R hn hR
  refine ⟨R', hdegImpl, fun S _ _ x y => ?_⟩
  let u : Pt p (Option ζ) (SharpInequalityReduction.ExplicitBoundsCarrier_2 K n (Option ζ)) := aevalIdentity p (fun _ => n) K
  let v : Pt p ζ (SharpInequalityReduction.ExplicitBoundsCarrier_2 K n (Option ζ)) := fun w => u (some w)
  let u' : Pt p (Option ζ) (SharpInequalityReduction.ExplicitBoundsCarrier_2 K n (Option ζ)) :=
      fun o => o.elim (u none) (u none * v ·)
  have hu0 : (u none).coeff 0 = X (⟨(none, 0), hn⟩ : elimInr fun _ : Option ζ => n) := by
    simp [u, aevalIdentity, WittVector.coeff_mk, hn]
    rfl
  have key : ev K _ u' R' = ((u none).coeff 0 ^ p ^ (n - 1)) ^ (n * k) * ev K _ v R :=
    coeffIdentity_244 logHeightLeFinrank u' v (hu0 ▸ X_ne_zero _) fun _ => rfl
  let z : Pt p (Option ζ) S := fun o => o.elim x y
  let ψ := ev K (fun _ : Option ζ => n) z
  have hu (o : Option ζ) : WittVector.truncate n (WittVector.map (ψ : _ →+* S) (u o)) =
      WittVector.truncate n (z o) :=
    wittVectorIdentity_2 (K := K) (dep := fun _ => n) z o
  have hx : ev K _ (fun o : Option ζ => o.elim 1 y * x) R' = ψ (ev K _ u' R') := by
    rw [subfieldIdentity]
    refine congrArg
        (fun f : SharpInequalityReduction.ExplicitBoundsCarrier_2 K n (Option ζ) →ₐ[K] S => f R') (evalIdentity_5 fun o => ?_)
    cases o with
    | none => exact (congrArg (WittVector.truncate n) (one_mul x)).trans (hu none).symm
    | some w =>
      change _ = WittVector.truncate n (WittVector.map (ψ : _ →+* S) (u none * u (some w)))
      rw [map_mul, map_mul, map_mul, hu none, hu (some w)]
      exact mul_comm _ _
  have hy : ev K _ (Pt.map (ψ : _ →+* S) v) R = ev K _ y R :=
    congrArg (fun f : SharpInequalityReduction.ExplicitBoundsCarrier_2 K n ζ →ₐ[K] S => f R) (evalIdentity_5 fun w => hu (some w))
  have hψ : ψ ((u none).coeff 0) = x.coeff 0 := by
    rw [hu0]
    exact depEqCoeff z _
  rw [hx, key, map_mul, map_pow, map_pow, subfieldIdentity, hy, hψ]

end ExplicitBounds.WittVectorMonotoneTheory
