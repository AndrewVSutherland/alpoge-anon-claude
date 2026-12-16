module
public import P.FixedDegreeWittMethod.LocalValuationBounds.EpErase

@[expose] public section

noncomputable section
namespace Arithmetic.WittVectorMethod.Loc
open MvPolynomial ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials Arithmetic.WittVectorMethod.Core

variable {p : ℕ} [Fact p.Prime]

section charFunDualInProof
variable {S : Type} [CommRing S]

theorem addIffWittVector {n : ℕ} {a b : WittVector p S} :
    rowInProof n a b ↔ WittVector.truncate n a = WittVector.truncate n b := by
  constructor
  · intro h
    exact TruncatedWittVector.ext fun k => by
      rw [WittVector.coeff_truncate, WittVector.coeff_truncate]
      exact h k k.isLt
  · intro h k hk
    have := congrArg (TruncatedWittVector.coeff ⟨k, hk⟩) h
    simpa only [WittVector.coeff_truncate] using this

omit [Fact p.Prime] [CommRing S] in
theorem rowInProof_8 {n : ℕ} {a b : WittVector p S} (h : rowInProof n a b) : rowInProof n b a :=
  fun k hk => (h k hk).symm

omit [Fact p.Prime] [CommRing S] in
theorem rowInProof_6 {n : ℕ} {a b c : WittVector p S} (h₁ : rowInProof n a b) (h₂ : rowInProof n b c) : rowInProof n a c :=
  fun k hk => (h₁ k hk).trans (h₂ k hk)

theorem mapMul_3 {n : ℕ} {a a' c c' : WittVector p S} (ha : rowInProof n a a') (hc : rowInProof n c c') :
    rowInProof n (a * c) (a' * c') := by
  rw [addIffWittVector] at ha hc ⊢
  rw [map_mul, map_mul, ha, hc]

theorem wittVector_97 {S' : Type} [CommRing S'] (f : S →+* S') {n : ℕ} {a b : WittVector p S} (h : rowInProof n a b) :
    rowInProof n (WittVector.map f a) (WittVector.map f b) := fun k hk => by
  rw [WittVector.map_coeff, WittVector.map_coeff, h k hk]

theorem wittVectorEqAeval_6 {ι : Type} (n : ℕ) (x : ι → WittVector p S) (P : MvPolynomial ι ℤ) :
    WittVector.truncate n (aeval x P) = aeval (fun l => WittVector.truncate n (x l)) P :=
  MvPolynomial.comp_aeval_apply x (WittVector.truncate n).toIntAlgHom P

theorem aevalInProof_67 {ι : Type} {n : ℕ} {x x' : ι → WittVector p S} (h : ∀ l, rowInProof n (x l) (x' l))
    (P : MvPolynomial ι ℤ) : rowInProof n (aeval x P) (aeval x' P) := by
  have hf : (fun l => WittVector.truncate n (x l)) = fun l => WittVector.truncate n (x' l) :=
    funext fun l => addIffWittVector.mp (h l)
  rw [addIffWittVector, wittVectorEqAeval_6, wittVectorEqAeval_6, hf]

theorem isUnitWittVector_3 [CharP S p] (n : ℕ) {a : WittVector p S} (ha : IsUnit (a.coeff 0)) :
    IsUnit (WittVector.truncate n a) := by
  obtain ⟨u, hu⟩ := ha
  let t : WittVector p S := WittVector.teichmuller p (↑u⁻¹ : S)
  let m : WittVector p S := 1 - a * t
  have hm0 : m.coeff 0 = 0 := by
    show WittVector.constantCoeff m = 0
    have ha0 : WittVector.constantCoeff a = ↑u := hu.symm
    have ht0Impl : WittVector.constantCoeff t = ↑u⁻¹ := WittVector.teichmuller_coeff_zero p _
    simp only [m, map_sub, map_one, map_mul, ha0, ht0Impl, Units.mul_inv, sub_self]
  have hm : ∀ k, WittVectorDegrees.ToIMulGeomSumTheory.Z k (m ^ k) := by
    intro k
    induction k with
    | zero => exact fun l hl => absurd hl (Nat.not_lt_zero l)
    | succ k ih =>
      rw [pow_succ]
      refine WittVectorDegrees.ToIMulGeomSumTheory.Z.mul ih fun l hl => ?_
      obtain rfl : l = 0 := by omega
      exact hm0
  have hnil : IsNilpotent (WittVector.truncate n m) := ⟨n, by
    rw [← map_pow]
    exact TruncatedWittVector.ext fun l => by
      rw [WittVector.coeff_truncate, hm n l l.isLt, TruncatedWittVector.coeff_zero]⟩
  have h1 := hnil.isUnit_one_sub
  have h2 : 1 - WittVector.truncate n m = WittVector.truncate n a * WittVector.truncate n t := by
    rw [← map_one (WittVector.truncate n), ← map_sub, ← map_mul]
    simp [m]
  rw [h2] at h1
  exact isUnit_of_mul_isUnit_left h1

theorem mapMulMulLeftCancel [CharP S p] {n : ℕ} {a c c' : WittVector p S} (ha : IsUnit (a.coeff 0))
    (h : rowInProof n (a * c) (a * c')) : rowInProof n c c' := by
  rw [addIffWittVector, map_mul, map_mul] at h
  exact addIffWittVector.mpr ((isUnitWittVector_3 n ha).mul_left_cancel h)

end charFunDualInProof

section Evaluation
variable {K : Type} [CommRing K] {ι : Type}

omit [Fact p.Prime] in
theorem evalIdentity_5 {dep : ι → ℕ} {S : Type} [CommRing S] [Algebra K S] {z z' : Pt p ι S}
    (h : ∀ l, rowInProof (dep l) (z l) (z' l)) (Q : idealMvPowerSeries K dep) : ev K dep z Q = ev K dep z' Q := by
  have hf : (fun v : elimInr dep => (z v.1.1).coeff v.1.2) = fun v => (z' v.1.1).coeff v.1.2 :=
    funext fun v => h v.1.1 v.1.2 v.2
  simp only [ev, hf]

theorem depIdentity_47 {dep : ι → ℕ} {S S' : Type} [CommRing S] [CommRing S'] [Algebra K S] [Algebra K S']
    (f : S →ₐ[K] S') (z : Pt p ι S) (Q : idealMvPowerSeries K dep) : ev K dep (Pt.map f.toRingHom z) Q = f (ev K dep z Q) := by
  simp only [ev, Pt.map, MvPolynomial.comp_aeval_apply, WittVector.map_coeff]
  rfl

theorem depToRingHom {dep : ι → ℕ} {S : Type} [CommRing S] [Algebra K S] (x : Pt p ι S) (l : ι) :
    rowInProof (dep l) (Pt.map (ev K dep x).toRingHom (aevalIdentity p dep K) l) (x l) := by
  intro k hk
  show (WittVector.map _ (aevalIdentity p dep K l)).coeff k = _
  rw [WittVector.map_coeff]
  have hu : (aevalIdentity p dep K l).coeff k = X (⟨(l, k), hk⟩ : elimInr dep) := by
    show (if h : k < dep l then X (⟨(l, k), h⟩ : elimInr dep) else 0) = _
    simp only [hk, ↓reduceDIte]
  rw [hu]
  exact MvPolynomial.aeval_X _ _

theorem aevalEqWittVector_2 {S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S') (z : Pt p ι S)
    (P : MvPolynomial ι ℤ) : aeval (Pt.map f z) P = WittVector.map f (aeval z P) :=
  (MvPolynomial.comp_aeval_apply z (WittVector.map f).toIntAlgHom P).symm

theorem aevalIdentity_760 {n : ℕ} {S : Type} [CommRing S] [Algebra K S] (x : Pt p ι S) (P : MvPolynomial ι ℤ)
    {k : ℕ} (hk : k < n) :
    (aeval x P).coeff k = ev K (fun _ => n) x ((aeval (aevalIdentity p (fun _ : ι => n) K) P).coeff k) := by
  have h := aevalInProof_67 (fun l => depToRingHom (K := K) (dep := fun _ : ι => n) x l) P
  rw [← h k hk, aevalEqWittVector_2, WittVector.map_coeff]
  rfl

end Evaluation

end Arithmetic.WittVectorMethod.Loc

open MvPolynomial ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials Arithmetic.WittVectorMethod.Core ArithmeticProofFramework.ResidueGeometry in
theorem Arithmetic.WittVectorMethod.Loc.specCommRingCat : Arithmetic.WittVectorMethod.Loc.IntermediateFieldAdjoinCondition_8 := by
  intro p _ σ ν ζ n D b i Q₀ R Ω _ _ j y hn hj hcaseImpl
  set U := aevalIdentity p (fun _ : σ ⊕ ν => n) (PrimeFieldClosure p) with hU
  set d : idealMvPowerSeries (PrimeFieldClosure p) (fun _ : σ ⊕ ν => n) := (aeval U D).coeff 0 with hSubEqD
  have hx0 : ∀ (S : Type) [CommRing S] [Algebra (PrimeFieldClosure p) S] (x : Pt p (σ ⊕ ν) S),
      (aeval x D).coeff 0 = ev (PrimeFieldClosure p) (fun _ : σ ⊕ ν => n) x d :=
    fun S _ _ x => aevalIdentity_760 x D hn
  have hjd : j d = (aeval (Pt.map j.toRingHom U) D).coeff 0 := by
    rw [aevalEqWittVector_2, WittVector.map_coeff]
    rfl
  by_cases hd0Impl : (aeval (Pt.map j.toRingHom U) D).coeff 0 = 0
  · have hd : d = 0 := hj (by rw [hjd, hd0Impl, map_zero])
    intro S _ _ x y' hunit _
    rw [hx0, hd, map_zero] at hunit
    have : Subsingleton S := subsingleton_of_zero_eq_one (isUnit_zero_iff.mp hunit)
    exact Subsingleton.elim _ _
  obtain ⟨hB, hC⟩ := hcaseImpl.resolve_left hd0Impl
  have hd : d ≠ 0 := fun h => hd0Impl (by rw [← hjd, h, map_zero])
  have hIsUnitIdentity_17 : IsUnit (j d) := IsUnit.mk0 _ (by rw [hjd]; exact hd0Impl)
  have hpowImpl : ∀ s : Submonoid.powers d, IsUnit (j s) := by
    rintro ⟨s, hs⟩
    obtain ⟨k, rfl⟩ := (Submonoid.mem_powers_iff _ _).mp hs
    simpa only [map_pow] using hIsUnitIdentity_17.pow k
  let j' : Localization.Away d →ₐ[PrimeFieldClosure p] Ω := IsLocalization.liftAlgHom (M := Submonoid.powers d) hpowImpl
  let powMembershipPowMemMem : idealMvPowerSeries (PrimeFieldClosure p) (fun _ : σ ⊕ ν => n) →ₐ[PrimeFieldClosure p] Localization.Away d := IsScalarTower.toAlgHom (PrimeFieldClosure p) _ _
  have hTruncate_3 : ∀ a, j' (powMembershipPowMemMem a) = j a := fun a => by
    simp [j', powMembershipPowMemMem, IsLocalization.liftAlgHom_apply, IsLocalization.lift_eq]
  have hInjectiveEqIsFractionRing : Function.Injective (algebraMap (idealMvPowerSeries (PrimeFieldClosure p) (fun _ : σ ⊕ ν => n)) (Localization.Away d)) :=
    IsLocalization.injective (M := Submonoid.powers d) (S := Localization.Away d)
      (powers_le_nonZeroDivisors_of_noZeroDivisors hd)
  have hInjectiveIdentity_36 : Function.Injective j' :=
    (IsLocalization.lift_injective_iff (M := Submonoid.powers d) (S := Localization.Away d)
      (g := j.toRingHom) hpowImpl).mpr fun a c => ⟨fun h => by rw [hInjectiveEqIsFractionRing h], fun h => by rw [hj h]⟩
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap (PrimeFieldClosure p) Ω).injective p
  have : Nontrivial (Localization.Away d) := hInjectiveEqIsFractionRing.nontrivial
  have : CharP (Localization.Away d) p :=
    charP_of_injective_algebraMap (algebraMap (PrimeFieldClosure p) (Localization.Away d)).injective p
  set SubGtCarrier : Pt p (σ ⊕ ν) (Localization.Away d) := Pt.map powMembershipPowMemMem.toRingHom U with presheafInProof_2
  have hDL : IsUnit ((aeval SubGtCarrier D).coeff 0) := by
    rw [presheafInProof_2, aevalEqWittVector_2, WittVector.map_coeff]
    simpa [powMembershipPowMemMem] using IsLocalization.Away.algebraMap_isUnit (S := Localization.Away d) d
  have hY : ∀ w, ∃ natAddZeta : WittVector p (Localization.Away d), rowInProof n (aeval SubGtCarrier D * natAddZeta) (aeval SubGtCarrier (b w)) := by
    intro w
    obtain ⟨natAddZeta, hMulEqAevalIdentity⟩ := WittVector.truncate_surjective (p := p) (n := n) (R := Localization.Away d)
      ((isUnitWittVector_3 n hDL).unit⁻¹ * WittVector.truncate n (aeval SubGtCarrier (b w)))
    refine ⟨natAddZeta, addIffWittVector.mpr ?_⟩
    rw [map_mul, hMulEqAevalIdentity, ← mul_assoc, IsUnit.mul_val_inv, one_mul]
  choose Y hY using hY
  have hmapU : Pt.map j'.toRingHom SubGtCarrier = Pt.map j.toRingHom U := by
    funext l
    refine WittVector.ext fun k => ?_
    simp only [presheafInProof_2, Pt.map, WittVector.map_coeff]
    exact hTruncate_3 _
  have hValuationEqOne : IsUnit ((aeval (Pt.map j.toRingHom U) D).coeff 0) := IsUnit.mk0 _ hd0Impl
  have hWittVectorEqBy_5 : ∀ w, rowInProof n (WittVector.map j'.toRingHom (Y w)) (y w) := by
    intro w
    refine mapMulMulLeftCancel hValuationEqOne ?_
    have h1 := wittVector_97 j'.toRingHom (hY w)
    rw [map_mul, ← aevalEqWittVector_2, ← aevalEqWittVector_2, hmapU] at h1
    rw [hB w]
    exact h1
  have E : powMembershipPowMemMem (ev (PrimeFieldClosure p) (fun _ : σ => n) (fun l => U (.inl l)) Q₀)
      = powMembershipPowMemMem ((U (.inr i)).coeff 0) ^ p ^ (n - 1) * ev (PrimeFieldClosure p) (fun _ : ζ => n) Y R := by
    apply hInjectiveIdentity_36
    have e1 : ev (PrimeFieldClosure p) (fun _ : σ => n) (fun l => Pt.map j.toRingHom U (.inl l)) Q₀
        = j (ev (PrimeFieldClosure p) (fun _ : σ => n) (fun l => U (.inl l)) Q₀) :=
      depIdentity_47 j (fun l => U (.inl l)) Q₀
    have e3Impl : ev (PrimeFieldClosure p) (fun _ : ζ => n) y R = j' (ev (PrimeFieldClosure p) (fun _ : ζ => n) Y R) := by
      rw [← depIdentity_47]
      exact evalIdentity_5 (fun w => rowInProof_8 (hWittVectorEqBy_5 w)) R
    rw [map_mul, map_pow, hTruncate_3, hTruncate_3, ← e1, ← e3Impl]
    simpa only [Pt.map, WittVector.map_coeff, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] using hC
  intro S _ _ x y' hunit heq
  rcases subsingleton_or_nontrivial S with hS | hS
  · exact Subsingleton.elim _ _
  have : CharP S p := charP_of_injective_algebraMap (algebraMap (PrimeFieldClosure p) S).injective p
  set φ := ev (PrimeFieldClosure p) (fun _ : σ ⊕ ν => n) x with hφ
  have hHasDerivAtEqDifferentiableAt : IsUnit (φ d) := by
    rw [← hx0 S x]
    exact hunit
  have hIsUnitEqBy_30 : ∀ s : Submonoid.powers d, IsUnit (φ s) := by
    rintro ⟨s, hs⟩
    obtain ⟨k, rfl⟩ := (Submonoid.mem_powers_iff _ _).mp hs
    simpa only [map_pow] using hHasDerivAtEqDifferentiableAt.pow k
  let φ' : Localization.Away d →ₐ[PrimeFieldClosure p] S := IsLocalization.liftAlgHom (M := Submonoid.powers d) hIsUnitEqBy_30
  have hTruncate_2 : ∀ a, φ' (powMembershipPowMemMem a) = φ a := fun a => by
    simp [φ', powMembershipPowMemMem, IsLocalization.liftAlgHom_apply, IsLocalization.lift_eq]
  have hUx : ∀ l, rowInProof n (Pt.map φ.toRingHom U l) (x l) := fun l =>
    depToRingHom (K := PrimeFieldClosure p) (dep := fun _ : σ ⊕ ν => n) x l
  have hToRingHomEqBy : ∀ l, rowInProof n (Pt.map φ'.toRingHom SubGtCarrier l) (x l) := by
    intro l
    have e : Pt.map φ'.toRingHom SubGtCarrier l = Pt.map φ.toRingHom U l := by
      refine WittVector.ext fun k => ?_
      simp only [presheafInProof_2, Pt.map, WittVector.map_coeff]
      exact hTruncate_2 _
    rw [e]
    exact hUx l
  have hRangeIffAeval : ∀ w, rowInProof n (WittVector.map φ'.toRingHom (Y w)) (y' w) := by
    intro w
    refine mapMulMulLeftCancel hunit (rowInProof_6 ?_ (rowInProof_8 (heq w)))
    have h1 := wittVector_97 φ'.toRingHom (hY w)
    rw [map_mul, ← aevalEqWittVector_2, ← aevalEqWittVector_2] at h1
    exact rowInProof_6 (mapMul_3 (rowInProof_8 (aevalInProof_67 hToRingHomEqBy D)) fun _ _ => rfl)
      (rowInProof_6 h1 (aevalInProof_67 hToRingHomEqBy (b w)))
  have e1 : ev (PrimeFieldClosure p) (fun _ : σ => n) (fun l => x (.inl l)) Q₀
      = φ' (powMembershipPowMemMem (ev (PrimeFieldClosure p) (fun _ : σ => n) (fun l => U (.inl l)) Q₀)) := by
    rw [hTruncate_2, ← depIdentity_47]
    exact evalIdentity_5 (fun l => rowInProof_8 (hUx (.inl l))) Q₀
  have e2 : (x (.inr i)).coeff 0 = φ' (powMembershipPowMemMem ((U (.inr i)).coeff 0)) := by
    rw [hTruncate_2, ← (hUx (.inr i)) 0 hn]
    simp [Pt.map, WittVector.map_coeff]
  have e3Impl : ev (PrimeFieldClosure p) (fun _ : ζ => n) y' R = φ' (ev (PrimeFieldClosure p) (fun _ : ζ => n) Y R) := by
    rw [← depIdentity_47]
    exact evalIdentity_5 (fun w => rowInProof_8 (hRangeIffAeval w)) R
  rw [e1, e2, e3Impl, E, map_mul, map_pow]
