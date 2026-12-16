import P.ResidueGeometry.WittLinearExtensions.LamSubmoduleCondition2
import P.ResidueGeometry.WittVectorReduction.LamAevalIdentity
import P.ResidueGeometry.WittVectorReduction.DisjointElimBind
import P.ResidueGeometry.WittLinearExtensions.LamSubmoduleSubfield

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModFibreTransportBotData
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction ArithmeticProofFramework.PrimePowerModules Arithmetic.AllDegreesForm
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure VectorModPow stableGLModPow basisVec ResidueGaussianGeometry PrimeDigitModel Core)

namespace LamSubmoduleCondition_11
variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D) {U : Set ℝ}
  {lam : ℝ≥0}

theorem gamIdentity_5 (ok : SubringLamCondition p (gam U) lam) {m : ℕ} (ι : ℕ ↪ ℕ) (g : ResidueGeometry.mixedRenamingGroup) {a : VectorModPow p m}
    (ha : SubgroupZModFinrankIdentityCondition a) {i : ℕ} (hi : i ≤ m + 1) :
    g • S.wittVectorLow (gam U) lam ι (isHomogeneousMemAlgebraMap a i) = S.G (gam U) (m + 1) i (ResidueGeometry.moveVar g (isHomogeneousIdentity ι a)) := by
  rw [S.lamEqWittVector (submoduleFgSpanSingleton a i), S.wittVectorEqAdd ok.pf ha hi, (S.eqvReflSubmoduleMatrix ok.pf hi).eqv g _ (lowDependsOn ha)]

theorem existsAtTopGam (hU : IsOpen U) (hI : U ⊆ windowRange p) (ok : SubringLamCondition p (gam U) lam) {o : ℕ} (ι : ℕ ↪ ℕ) {a : VectorModPow p o}
    (ha : a 0 = 1) (N' : MatrixZModCondition W.M) (hu : N'.up = S.wittVectorLow (gam U) lam ι (aevalIdentity_2 (basisVec 0 : VectorModPow p o)))
    (hd : N'.totalDegreeIffEval = S.wittVectorLow (gam U) lam ι (hyp (1 : stableGLModPow p o) 0)) :
    ∃ c : ℝ, ∀ᶠ D in atTop, N'.TorCondition p D c (S.wittVectorLow (gam U) lam ι (aevalIdentity_2 a)) := by
  obtain ⟨Ω, X, φ, hφ, e⟩ := S.gamIdentity_4 hU hI ok o ι
  have hN : N' = (X.nlImpl 0).map hφ := MatrixZModCondition.ext
    (by rw [hu, ← e _ (.inl (Submodule.fg_span_singleton _)), ← X.aevalIdentityIdentity_2]; rfl)
    (by rw [hd, ← e _ (.inr (filterUpwardsEventuallyNeAtTop _ _)), ← X.submoduleIdentityPowBoundEq]; rfl)
  obtain ⟨c, hc⟩ := X.subringConditionFinsupp ha
  refine ⟨c, hc.mono fun D hD => ?_⟩
  rw [hN, ← e _ (.inl (Submodule.fg_span_singleton _))]
  exact (MatrixZModCondition.TorCondition.isHomogeneousIff_2 hφ).2 (hD ())

end LamSubmoduleCondition_11

open LamSubmoduleCondition_11 in
theorem lamElimBind : LamSubmoduleCondition_11 := by
  intro p _ _ W _ Dg S U lam m hU hI ok o ho ι c Za N' _ hred _ hMulEqDivMulLeSelf lamHunif_5
  have hle : o + 1 ≤ m + 1 := ho
  set I := ({elimBind p o ι 1, elimBind p m ι 1} : Finset _)
  have hPolynomialIdentityEqBy_2 : ResidueGeometry.IsUniformLocal fun ω => ResidueGeometry.lowDigits p (o + 1) (isHomogeneousIdentity ι (basisVec 1 : VectorModPow p m) ω) := by
    have := (submoduleZModSubmoduleSubfield (ι := ι) (l := 1) (m := m)).comp
      (ResidueGeometry.cardEqFintypeCardCardSubtype (ZMod.castHom (pow_dvd_pow p hle) (ZMod (p ^ (o + 1)))).toAddMonoidHom
        (ZMod.castHom_surjective (pow_dvd_pow p hle)))
    simp only [ResidueGeometry.polynomialIdentityEqZMod hle]
    exact this
  obtain ⟨g, hg, hgvImpl⟩ := ResidueGeometry.conj (Z := isHomogeneousIdentity ι (basisVec 1 : VectorModPow p o))
    (Z' := fun ω => ResidueGeometry.lowDigits p (o + 1) (isHomogeneousIdentity ι (basisVec 1 : VectorModPow p m) ω)) (I := I)
    (dependsOnSubmoduleSubfield (by simp [I]))
    (fun _ _ h => congrArg (ResidueGeometry.lowDigits p (o + 1)) (dependsOnSubmoduleSubfield (by simp [I]) h))
    (ResidueGeometry.ExportDependsOnTheory.bothInProof submoduleZModSubmoduleSubfield hPolynomialIdentityEqBy_2)
  have hd : Disjoint {elimBind p o ι 0} I := Finset.disjoint_singleton_left.2 (by
    simp only [I, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun e => zero_ne_one (ι.injective (congrArg Prod.snd e)),
      fun e => zero_ne_one (ι.injective (congrArg Prod.snd e))⟩)
  have hLocIdentity_12 : ResidueGeometry.moveVar g (isHomogeneousIdentity ι (basisVec 0 : VectorModPow p o)) = isHomogeneousIdentity ι (basisVec 0) :=
    IsAlgClosedCharZeroCondition.PrimeNeZeroCondition_16.locEqZ_3 hg hd (dependsOnSubmoduleSubfield (Finset.mem_singleton_self _))
  set a : VectorModPow p o := basisVec 0 + (p : ZMod (p ^ (o + 1))) ^ c • basisVec 1
  have ha : a 0 = 1 := by simp [a]
  have hy : S.G (gam U) (o + 1) (o + 1) (fun ω => ResidueGeometry.lowDigits p (o + 1) (Za ω + (p : ZMod (p ^ (m + 1))) ^ c *
      isHomogeneousIdentity ι (basisVec 1 : VectorModPow p m) ω)) = g • S.wittVectorLow (gam U) lam ι (aevalIdentity_2 a) := by
    rw [show aevalIdentity_2 a = isHomogeneousMemAlgebraMap a (o + 1) from (addEqSpan a).symm, gamIdentity_5 S ok ι g (isUnitOneDFunLike ha) le_rfl]
    congr 1
    funext ω
    have e0 := congrFun hLocIdentity_12 ω
    have e1 := congrFun hgvImpl ω
    have ez := congrFun hred ω
    simp only [ResidueGeometry.moveVar, Function.comp_apply] at e0 e1 ez ⊢
    simp only [a, isHomogeneousIdentity, ResidueGeometry.formEqSym, ResidueGeometry.mulEqMvPolynomial] at e0 e1 ⊢
    have hp : ResidueGeometry.lowDigits p (o + 1) ((p : ZMod (p ^ (m + 1))) ^ c) = (p : ZMod (p ^ (o + 1))) ^ c := by
      rw [ResidueGeometry.polynomialIdentityEqZMod hle, map_pow, map_natCast]
    rw [ResidueGeometry.polynomialIdentityIdentity_2 hle, ResidueGeometry.polynomialIdentityIdentity hle, ez, e0, e1, hp]
  have up := (IsAlgClosedCharZeroCondition.lamAevalIdentity p W Dg S U lam o hU hI ok ι 0 (o + 1) le_rfl).2 g I hg hd
  have totalDegreeIffEval := (lamSubmoduleSubfield p W Dg S U lam o ι 0 hU hI ok).2 g I hg hd
  have hfix : N'.map (W.rank_act g) = N' := MatrixZModCondition.ext (by show g • N'.up = N'.up; rw [hMulEqDivMulLeSelf]; exact up)
    (by show g • N'.totalDegreeIffEval = N'.totalDegreeIffEval; rw [lamHunif_5]; exact totalDegreeIffEval)
  obtain ⟨c', hc'⟩ := existsAtTopGam S hU hI ok ι ha N' hMulEqDivMulLeSelf lamHunif_5
  refine ⟨c', hc'.mono fun D hD => ?_⟩
  have key := (MatrixZModCondition.TorCondition.isHomogeneousIff_2 (W.rank_act g)).2 hD
  rw [hfix] at key
  rw [hy]
  exact key

end Arithmetic.AllDegreesForm.ModFibreTransportBotData
