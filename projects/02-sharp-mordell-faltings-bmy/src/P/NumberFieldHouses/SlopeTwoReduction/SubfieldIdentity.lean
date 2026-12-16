import P.NumberFieldHouses.SlopeTwoReduction.UseExt

noncomputable section
namespace Arithmetic.Flat
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic.AllDegreesForm

namespace PrimeMvPolynomialCondition_9

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {ι : Type}

theorem evalIdentity_321 {A B σ : Type} [CommRing A] [CommRing B] (k : A →+* B) (g : σ → A)
    (f : MvPolynomial σ ℤ) : k (eval₂ (Int.castRingHom A) g f) = eval₂ (Int.castRingHom B) (k ∘ g) f := by
  rw [eval₂_comp_left]
  congr 1
  exact RingHom.ext_int _ _

theorem aevalIdentityEqElimInr (l : ι) (j : ℕ) :
    (aevalIdentity p (fun _ : ι => n) (ResidueGeometry.PrimeFieldClosure p) l).coeff j = if h : j < n then X ⟨(l, j), h⟩ else 0 := rfl

theorem subfieldEqCoeff_5 {S : Type} [CommRing S] [Algebra (ResidueGeometry.PrimeFieldClosure p) S] (z : Pt p ι S) (v : elimInr fun _ : ι => n) :
    ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => n) z (X v) = (z v.1.1).coeff v.1.2 := by
  simp [ev]

theorem subfieldEqAeval_5 (z : ι → WittVectorSubfieldCarrier p) (f : MvPolynomial ι ℤ) {j : ℕ} (hj : j < n) :
    ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => n) z ((symbol p n f).coeff j) = (aeval z f).coeff j := by
  have h1 : ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => n) z ((symbol p n f).coeff j) =
      (WittVector.map (ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => n) z).toRingHom (symbol p n f)).coeff j :=
    (WittVector.map_coeff _ _ _).symm
  have key : ∀ w : WittVectorSubfieldCarrier p, w.coeff j = (WittVector.truncate (p := p) n w).coeff ⟨j, hj⟩ := fun w =>
    (WittVector.coeff_truncate w ⟨j, hj⟩).symm
  rw [h1, key, key (aeval z f), symbol, evalIdentity_321, evalIdentity_321, aeval_def, algebraMap_int_eq,
    evalIdentity_321]
  congr 2
  funext l
  ext i
  simp only [Function.comp_apply, WittVector.coeff_truncate, WittVector.map_coeff, aevalIdentityEqElimInr, dif_pos i.2]
  exact subfieldEqCoeff_5 z ⟨(l, i), i.2⟩

theorem evalIdentity_112 (f : MvPolynomial ι ℤ) : mvPolynomialSubfield p n f =
    eval₂ (Int.castRingHom _) (fun l => (aevalIdentity p (fun _ : ι => n) (ResidueGeometry.PrimeFieldClosure p) l).coeff 0 ^ p ^ (n - 1)) f := by
  rw [mvPolynomialSubfield, grpOver, aeval_def, eval₂_map]
  congr 1

theorem subfieldEqAeval_4 (hn : 0 < n) (z : ι → WittVectorSubfieldCarrier p) (f : MvPolynomial ι ℤ) :
    ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => n) z (mvPolynomialSubfield p n f) = (aeval z f).coeff 0 ^ p ^ (n - 1) := by
  haveI : CharP (ResidueGeometry.PrimeFieldClosure p) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (ResidueGeometry.PrimeFieldClosure p)).injective p
  have h1 : (aeval z f).coeff 0 ^ p ^ (n - 1) =
      iterateFrobenius (ResidueGeometry.PrimeFieldClosure p) p (n - 1) (WittVector.constantCoeff (aeval z f)) := by
    rw [iterateFrobenius_def]
    rfl
  have h2 := evalIdentity_321 (ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => n) z).toRingHom
    (fun l => (aevalIdentity p (fun _ : ι => n) (ResidueGeometry.PrimeFieldClosure p) l).coeff 0 ^ p ^ (n - 1)) f
  rw [h1, evalIdentity_112, aeval_def, algebraMap_int_eq, evalIdentity_321, evalIdentity_321]
  refine h2.trans ?_
  congr 1
  funext l
  change ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => n) z ((aevalIdentity p (fun _ : ι => n) (ResidueGeometry.PrimeFieldClosure p) l).coeff 0 ^ p ^ (n - 1)) =
    iterateFrobenius (ResidueGeometry.PrimeFieldClosure p) p (n - 1) ((z l).coeff 0)
  rw [map_pow, aevalIdentityEqElimInr, dif_pos hn, iterateFrobenius_def]
  exact congrArg (· ^ p ^ (n - 1)) (subfieldEqCoeff_5 z ⟨(l, 0), hn⟩)

theorem subfieldEqZero_3 {κ : Type} {k : ℕ} {ρ : κ → MvPolynomial ι ℤ} (z : ι → WittVectorSubfieldCarrier p) (hz : ∀ i, aeval z (ρ i) = 0)
    {P : ExpSymSubmoduleValuationSubringData p n ι} (hP : P ∈ submoduleInProof_57 p n k ρ) : ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => n) z P = 0 := by
  have hle : submoduleInProof_57 p n k ρ ≤ LinearMap.ker (ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => n) z).toLinearMap := by
    rw [submoduleInProof_57]
    refine Submodule.mul_le.2 fun a ha b _ => ?_
    rw [submoduleInProof_15, Submodule.mem_map] at ha
    obtain ⟨G, hG, rfl⟩ := ha
    rw [LinearMap.mem_ker, AlgHom.toLinearMap_apply, map_mul, AlgHom.toLinearMap_apply]
    have hcomp : ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => n) z (ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : κ => n)
        (fun i => symbol p n (ρ i)) G) = aeval (fun _ => (0 : ResidueGeometry.PrimeFieldClosure p)) G := by
      rw [ev, ← AlgHom.comp_apply, ev, comp_aeval]
      congr 2
      funext v
      exact (subfieldEqAeval_5 (n := n) (j := v.1.2) z (ρ v.1.1) v.2).trans (by rw [hz, WittVector.zero_coeff])
    rw [hcomp, aeval_zero', Algebra.algebraMap_self, RingHom.id_apply]
    have h0 : constantCoeff G = 0 := by
      rw [constantCoeff_eq]
      by_contra h
      have hs := ((mem_restrictSupport_iff _).1 hG.1) (mem_support_iff.2 h)
      simp [asIdealEqP] at hs
      exact absurd hs (by norm_num)
    rw [h0, zero_mul]
  exact hle hP

theorem subfieldIdentity_36 {Φ Ψ : Type} (z' : Ext ι Φ Ψ → WittVectorSubfieldCarrier p) (P : ExpSymSubmoduleValuationSubringData p n ι) :
    ev (ResidueGeometry.PrimeFieldClosure p) (fun _ => n) z' (castSuccEqLast p n P) = ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => n) (fun l => z' (.inl l)) P := by
  have h : (ev (ResidueGeometry.PrimeFieldClosure p) (fun _ => n) z').comp
      (ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => n) fun l => aevalIdentity p (fun _ : Ext ι Φ Ψ => n) (ResidueGeometry.PrimeFieldClosure p) (.inl l)) =
      ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => n) fun l => z' (.inl l) := by
    apply MvPolynomial.algHom_ext
    intro v
    rw [AlgHom.comp_apply, subfieldEqCoeff_5, aevalIdentityEqElimInr, dif_pos v.2, subfieldEqCoeff_5]
    exact subfieldEqCoeff_5 z' _
  exact AlgHom.congr_fun h P

end PrimeMvPolynomialCondition_9

theorem subfieldIdentity_21 : PrimeMvPolynomialCondition_9 := by
  intro p _ n k ι κ ρ z hn
  exact ⟨fun f => PrimeMvPolynomialCondition_9.subfieldEqAeval_4 hn z f, fun f j hj => PrimeMvPolynomialCondition_9.subfieldEqAeval_5 z f hj,
    fun hz P hP => PrimeMvPolynomialCondition_9.subfieldEqZero_3 z hz hP, fun Φ Ψ z' P => PrimeMvPolynomialCondition_9.subfieldIdentity_36 z' P⟩

end Arithmetic.Flat
