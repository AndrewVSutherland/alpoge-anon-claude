module
public import P.TranscendenceValuations.MordellLangCurves.CorollariesCondition

@[expose] public section

namespace Corollaries.DerivationIsFractionRingTheory

open TrivSqZeroExt

variable {E A L : Type} [Field E] [CommRing A] [Algebra E A] [Field L] [Algebra A L]

private def trivSqZeroExt_4 (D : Derivation E A A) : A →+* TrivSqZeroExt L L where
  toFun a := inl (algebraMap A L a) + inr (algebraMap A L (D a))
  map_one' := by ext <;> simp
  map_mul' a b := by
    ext
    · simp only [fst_mul, fst_add, fst_inl, fst_inr, map_mul, add_zero]
    · simp only [snd_mul, fst_add, snd_add, fst_inl, snd_inl, fst_inr, snd_inr, map_mul,
        Derivation.leibniz, smul_eq_mul, map_add, op_smul_eq_smul, zero_add, add_comm]
  map_zero' := by ext <;> simp
  map_add' a b := by
    ext <;> simp only [fst_add, snd_add, fst_inl, snd_inl, fst_inr, snd_inr, map_add, add_zero,
      zero_add]

private lemma algebraMapInProof_100 (D : Derivation E A A) (a : A) :
    (trivSqZeroExt_4 (L := L) D a).fst = algebraMap A L a := by
  simp [trivSqZeroExt_4]

private lemma algebraMapRingHom_4 (D : Derivation E A A) (a : A) :
    (trivSqZeroExt_4 (L := L) D a).snd = algebraMap A L (D a) := by
  simp only [trivSqZeroExt_4, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, snd_add, snd_inl,
    snd_inr, zero_add]

variable [IsDomain A] [IsFractionRing A L]

private noncomputable def trivSqZeroExt_8 (D : Derivation E A A) : L →+* TrivSqZeroExt L L :=
  IsLocalization.lift (M := nonZeroDivisors A) (g := trivSqZeroExt_4 D) fun y ↦
    isUnit_iff_isUnit_fst.2 <| isUnit_iff_ne_zero.2 <| by
      rw [algebraMapInProof_100]
      exact IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors y.2

private lemma algebraMapIsLocalization (D : Derivation E A A) (a : A) :
    trivSqZeroExt_8 (L := L) D (algebraMap A L a) = trivSqZeroExt_4 D a :=
  IsLocalization.lift_eq (M := nonZeroDivisors A) _ _

private lemma zIdentity_93 (D : Derivation E A A) (z : L) :
    (trivSqZeroExt_8 D z).fst = z := by
  have : (fstHom L L L).toRingHom.comp (trivSqZeroExt_8 D) = RingHom.id L :=
    IsLocalization.ringHom_ext (nonZeroDivisors A) <| RingHom.ext fun a ↦ by
      simp [algebraMapIsLocalization, algebraMapInProof_100]
  exact RingHom.congr_fun this z

variable [Algebra E L] [IsScalarTower E A L]

private noncomputable def derivationInProof_111 (D : Derivation E A A) : Derivation E L L :=
  Derivation.mk'
    { toFun z := (trivSqZeroExt_8 D z).snd
      map_add' x y := by simp
      map_smul' c z := by
        rw [Algebra.smul_def, IsScalarTower.algebraMap_apply E A L, map_mul,
          algebraMapIsLocalization, snd_mul, zIdentity_93]
        simp [algebraMapInProof_100, algebraMapRingHom_4, Algebra.smul_def,
          ← IsScalarTower.algebraMap_apply] }
    fun x y ↦ by simp [zIdentity_93, add_comm, mul_comm]

theorem derivationAlgebraMap : IsDomainIsFractionRingCondition_5 := by
  intro E A L _ _ _ _ _ _ _ _ _ D
  refine ⟨derivationInProof_111 D, fun a ↦ ?_⟩
  change (trivSqZeroExt_8 D (algebraMap A L a)).snd = _
  rw [algebraMapIsLocalization, algebraMapRingHom_4]

end Corollaries.DerivationIsFractionRingTheory
