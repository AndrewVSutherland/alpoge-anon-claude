module
public import P.WittLinearExtension.TeichmullerWords.ArithmeticAllDegreesFormCondition
public import P.ResidueGeometry.GroupActionModules.RhsTor
public import P.ResidueGeometry.GroupActionModules.EraseNeTor
public import P.ResidueGeometry.GroupActionModules.DomLCongrSingleK
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.TendstoNhdsUniqueLeAntisymm
public import P.ResidueGeometry.GroupActionModules.ColIdentityCoeff
public import P.ResidueGeometry.GroupActionModules.FrangeAct
public import P.ResidueGeometry.GroupActionModules.GroupWithZeroEqZeroOrUnit
public import P.ResidueGeometry.GroupActionModules.RhsHl
public import P.ResidueGeometry.GroupActionModules.MonoidAlgebraMapDomainAdd
public import P.CellFunctionalCalculus.CellStabilisers.OrderIsoSymmApplyLe

@[expose] public section

open Filter
noncomputable section
namespace ArtinLSeries.WittLinearExtension.ModuleRealization
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules ArithmeticProofFramework.ResidueGeometry ArtinLSeries.WittLinearExtension
namespace ArithmeticAllDegreesFormCondition_9

section Witt
variable {A : Type} [CommRing A]

private def matrixInProof_320 (A : Type) [CommRing A] : monoidAlgebraColIdentity A →ₐ[ℤ] A := MonoidAlgebra.lift ℤ A A (MonoidHom.id A)

private theorem matrixEqT_2 (t : A) : matrixInProof_320 A (colIdentity t) = t := by simp [matrixInProof_320, colIdentity]

private theorem monoidAlgebraInductionOnEq {B : Type} [AddCommGroup B] (f g : monoidAlgebraColIdentity A →+ B) (h : ∀ t, f (colIdentity t) = g (colIdentity t))
    (χ : monoidAlgebraColIdentity A) : f χ = g χ := by
  induction χ using MonoidAlgebra.induction_on with
  | of t => exact h t
  | add _ _ hx hy => rw [map_add, map_add, hx, hy]
  | smul z _ hx => rw [map_zsmul, map_zsmul, hx]

private def addMonoidHomMk_3 (A : Type) [CommRing A] : A →+ monoidAlgebraColIdentity A ⧸ colLeSpan A :=
  AddMonoidHom.mk' (fun t => Ideal.Quotient.mk _ (colIdentity t)) fun s t => by
    rw [← map_add, eq_comm, Ideal.Quotient.eq]
    exact matrixMembership_8 s t

private theorem keyIdealMem {χ : monoidAlgebraColIdentity A} (h : matrixInProof_320 A χ = 0) : χ ∈ colLeSpan A := by
  have key : Ideal.Quotient.mk (colLeSpan A) χ = addMonoidHomMk_3 A (matrixInProof_320 A χ) :=
    monoidAlgebraInductionOnEq (Ideal.Quotient.mk (colLeSpan A) : monoidAlgebraColIdentity A →+ monoidAlgebraColIdentity A ⧸ colLeSpan A)
      ((addMonoidHomMk_3 A).comp (matrixInProof_320 A : monoidAlgebraColIdentity A →+ A)) (fun t => by
        change Ideal.Quotient.mk (colLeSpan A) (colIdentity t) = addMonoidHomMk_3 A (matrixInProof_320 A (colIdentity t))
        rw [matrixEqT_2]
        rfl) χ
  rw [← Ideal.Quotient.eq_zero_iff_mem, key, h, map_zero]

variable (p : ℕ) [Fact p.Prime] [CharP A p] [PerfectRing A p]

omit [Fact p.Prime] [PerfectRing A p] in
private theorem mapNatCastCharPMem : (p : monoidAlgebraColIdentity A) ∈ colLeSpan A :=
  keyIdealMem (by rw [map_natCast, CharP.cast_eq_zero])

private theorem idealBound_12 : colLeSpan A ≤ colLeSpan A * colLeSpan A ⊔ Ideal.span {(p : monoidAlgebraColIdentity A)} := by
  have hp : p.Prime := Fact.out
  refine Ideal.span_le.2 ?_
  rintro _ ⟨s, t, rfl⟩
  obtain ⟨a, rfl⟩ := surjective_frobenius A p s
  obtain ⟨b, rfl⟩ := surjective_frobenius A p t
  obtain ⟨u, hu⟩ := exists_add_pow_prime_eq hp (colIdentity a) (colIdentity b)
  obtain ⟨v, hvImpl⟩ := exists_add_pow_prime_eq hp (matrixInProof_73 a b) (colIdentity (a + b))
  have hsum : matrixInProof_73 a b + colIdentity (a + b) = colIdentity a + colIdentity b := by rw [matrixInProof_73, sub_add_cancel]
  have key : matrixInProof_73 (frobenius A p a) (frobenius A p b) =
      matrixInProof_73 a b ^ p + p * (matrixInProof_73 a b * colIdentity (a + b) * v - colIdentity a * colIdentity b * u) := by
    rw [matrixInProof_73, ← map_add]
    simp only [frobenius_def, colIdentityIdentity_2]
    rw [hsum] at hvImpl
    linear_combination hvImpl - hu
  rw [key]
  refine Submodule.add_mem_sup ?_ (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _))
  rw [← sq]
  exact Ideal.pow_le_pow_right hp.two_le (Ideal.pow_mem_pow (matrixMembership_8 a b) p)

private theorem idealBound_11 (n : ℕ) : colLeSpan A ≤ colLeSpan A ^ n ⊔ Ideal.span {(p : monoidAlgebraColIdentity A)} := by
  induction n with
  | zero => simp
  | succ n ih =>
    refine (idealBound_12 p).trans (sup_le ((Ideal.mul_mono_left ih).trans ?_) le_sup_right)
    rw [Ideal.sup_mul, pow_succ]
    exact sup_le_sup_left Ideal.mul_le_left _

omit [CharP A p] [PerfectRing A p] in
private theorem aevalIdentityEqMatrix (χ : monoidAlgebraColIdentity A) : (aevalIdentity_4 p A χ).coeff 0 = matrixInProof_320 A χ :=
  monoidAlgebraInductionOnEq ((WittVector.constantCoeff : WittVector p A →+* A).toAddMonoidHom.comp
    (aevalIdentity_4 p A : monoidAlgebraColIdentity A →+ WittVector p A)) (matrixInProof_320 A : monoidAlgebraColIdentity A →+ A) (fun t => by
      change (aevalIdentity_4 p A (colIdentity t)).coeff 0 = matrixInProof_320 A (colIdentity t)
      rw [aevalIdentityEqWittVector, matrixEqT_2, WittVector.teichmuller_coeff_zero]) χ

private theorem wittVectorDvdAevalIdentity {n : ℕ} {χ : monoidAlgebraColIdentity A} (h : χ ∈ colLeSpan A ^ n) :
    (p : WittVector p A) ^ n ∣ aevalIdentity_4 p A χ := by
  have h₁ : (colLeSpan A).map (aevalIdentity_4 p A) ≤ Ideal.span {(p : WittVector p A)} := by
    rw [Ideal.map_le_iff_le_comap]
    refine Ideal.span_le.2 ?_
    rintro _ ⟨s, t, rfl⟩
    rw [SetLike.mem_coe, Ideal.mem_comap, WittVector.mem_span_p_iff_coeff_zero_eq_zero, aevalIdentityEqMatrix]
    simp [matrixInProof_73, matrixEqT_2]
  rw [← Ideal.mem_span_singleton, ← Ideal.span_singleton_pow]
  refine Ideal.pow_right_mono h₁ n ?_
  rw [← Ideal.map_pow]
  exact Ideal.mem_map_of_mem _ h

theorem powMembership_8 {n : ℕ} {χ : monoidAlgebraColIdentity A} (h : (p : WittVector p A) ^ n ∣ aevalIdentity_4 p A χ) :
    χ ∈ colLeSpan A ^ n := by
  induction n generalizing χ with
  | zero => simp
  | succ n ih =>
    have hχ : χ ∈ colLeSpan A := by
      refine keyIdealMem ?_
      rw [← aevalIdentityEqMatrix p, ← WittVector.mem_span_p_iff_coeff_zero_eq_zero, Ideal.mem_span_singleton]
      exact (dvd_pow_self _ n.succ_ne_zero).trans h
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 (idealBound_11 p (n + 1) hχ)
    obtain ⟨ψ, rfl⟩ := Ideal.mem_span_singleton'.1 hb
    rw [map_add, dvd_add_right (wittVectorDvdAevalIdentity p ha), map_mul, map_natCast] at h
    obtain ⟨w, hw⟩ := h
    have hψ : aevalIdentity_4 p A ψ = (p : WittVector p A) ^ n * w := by
      refine sub_eq_zero.1 (WittVector.eq_zero_of_p_mul_eq_zero _ ?_)
      linear_combination hw
    refine add_mem ha ?_
    rw [pow_succ]
    exact Ideal.mul_mem_mul (ih ⟨w, hψ⟩) (mapNatCastCharPMem p)

end Witt

end ArithmeticAllDegreesFormCondition_9
end ArtinLSeries.WittLinearExtension.ModuleRealization
