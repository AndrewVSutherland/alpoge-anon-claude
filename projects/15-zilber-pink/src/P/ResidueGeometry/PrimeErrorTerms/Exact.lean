module
public import P.ResidueGeometry.PrimeErrorTerms.BackLine
public import P.ResidueGeometry.FiltrationSystems.MatrixConditionGtFinsuppSingle
public import P.ResidueGeometry.AdaptedBases.AlgebraMapIdentity
import P.ResidueGeometry.FiltrationSystems.SubmoduleSubfield

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules
open RadialMetricAction ResidueGeometry
variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {D : PrimeDigitModel W} [W.IsDense] (S : PrimePowerFiltrationSystem D) {U : Set ℝ}
  (hU : IsOpen U) (hI : U ⊆ windowRange p) {lam : ℝ≥0} (ok : SubringLamCondition p (gam U) lam)
namespace PrimePowerFiltrationSystem
include hU hI ok

theorem measurePrimeGam (m : ℕ) (ι : ℕ ↪ ℕ) : SubfieldSubringFlatModulesData m (weightInner p (gam U) (gam U)) (S.wittVectorLow (gam U) lam ι) :=
  ⟨S.lamInProof_23 ok, S.coneLam_2 ok, S.atTopAnd ok, fun g => (S.algebraMapIdentity hU hI ok g).1,
    fun g => (S.algebraMapIdentity hU hI ok g).2⟩

theorem gamIdentity_4 (m : ℕ) (ι : ℕ ↪ ℕ) :
    ∃ (Ω : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)) (X : SubfieldActSubgroupZModModulesData m Ω (weightInner p (gam U) (gam U))) (φ : Ω.toSubmoduleSystem.Hom W.M.toSubmoduleSystem)
      (hφ : FiniteMassSubmoduleSystem.SubAppCondition φ),
      ∀ N, ModulesCondition N → FiniteMassSubmoduleSystem.mapFiltration φ (hφ Unit) (X.ζ N) = S.wittVectorLow (gam U) lam ι N :=
  PrimePowerModules.gamIdentity_4 (S.measurePrimeGam hU hI ok m ι) (S.matrixConditionGtFinsuppSingle ok) fun l _ hj => S.lamEqFinrankIdentity ok l hj

omit hU hI in
private theorem gamIdentity_5 {m : ℕ} (ι : ℕ ↪ ℕ) (g : mixedRenamingGroup) {a : VectorModPow p m} (ha : SubgroupZModFinrankIdentityCondition a) {i : ℕ}
    (hi : i ≤ m + 1) :
    g • S.wittVectorLow (gam U) lam ι (isHomogeneousMemAlgebraMap a i) = S.G (gam U) (m + 1) i (moveVar g (isHomogeneousIdentity ι a)) := by
  rw [S.lamEqWittVector (submoduleFgSpanSingleton _ _), S.wittVectorEqAdd ok.pf ha hi]
  exact (S.eqvReflSubmoduleMatrix ok.pf hi).eqv g _ (lowDependsOn (ι := ι) ha)

omit hU hI in
private theorem matrixEqZero_51 {m m' : ℕ} {ι ι' : ℕ ↪ ℕ} (h : ∀ l l', ι l ≠ ι' l') {N : subringInProof_5 p m}
    {N' : subringInProof_5 p m'} (hN : ModulesCondition N) (hN' : ModulesCondition N') :
    conePairing (S.wittVectorLow (gam U) lam ι N) (S.wittVectorLow (gam U) lam ι' N') = 0 := by
  obtain ⟨topInProof_2, d, on⟩ := S.lamRangeImage (ι := ι) ok hN
  obtain ⟨-, d', hcovInProof⟩ := S.lamRangeImage (ι := ι') ok hN'
  exact matrixEqZero_6 (disjointInProof h _ _ d d') topInProof_2 on hcovInProof

variable [NeZero p]

omit hU hI in
private theorem gamIdentity_16 {m n : ℕ} (hm : m < n) {L : MixedSampleSpace → ZMod (p ^ n)}
    (hL : IsUniformLocal fun ω (_ : Unit) => L ω) {i : Fin n} (hi : (i : ℕ) ≤ m) :
    S.G (gam U) (m + 1) (i + 1) (lowDigits p (m + 1) ∘ L) =
      S.gramEqDet (gam U) n (fun _ : Unit => L) (Pi.single ((), i) 1) := by
  rw [S.finsuppIdentity_3 ok.pf hL, ← S.addIdentityFilterEq (Nat.succ_le_succ hi) hm]

theorem detGtFromBlocks {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ] (j : σ → ℕ)
    (E : σ × Bool → MixedSampleSpace → ZMod (p ^ n)) (hj : ∀ β, j β < n) (hE : IsUniformLocal fun ω α => E α ω) :
    Nonempty (SubmoduleZModSubfieldModulesData (S.gramEqDet (gam U) n) (weightInner p (gam U) (gam U)) j E) := by
  obtain ⟨ι, g, sep, hg⟩ := pairwiseGtDisjoint hj hE
  choose Ω X φ hφ e using fun β => S.gamIdentity_4 hU hI ok (j β) (ι β)
  have move : ∀ β N, ModulesCondition N → FiniteMassSubmoduleSystem.mapFiltration ((W.act.hom g).comp (φ β)) ((hφ β).comp (W.rank_act g) Unit)
      ((X β).ζ N) = g • S.wittVectorLow (gam U) lam (ι β) N := fun β N hN => by rw [← e β N hN]; rfl
  have aevalIdentity_50 : ∀ β, moveVar g (isHomogeneousIdentity (ι β) (basisVec 1 : VectorModPow p (j β))) = lowDigits p (j β + 1) ∘ E (β, true) :=
    fun β => by rw [isHomogeneousIdentity, finsuppEqCoord]; exact hg β true
  refine ⟨⟨Ω, X, fun β => (W.act.hom g).comp (φ β), fun β => (hφ β).comp (W.rank_act g),
    fun β β' N N' ne hN hN' => ?_, fun β y i hi => ?_, fun β i hi => ?_⟩⟩
  · rw [move β N hN, move β' N' hN', matrixIdentity_11]
    exact S.matrixEqZero_51 ok (fun l l' h => ne (sep β β' l l' h)) hN hN'
  · rw [move β _ (.inl (submoduleFgSpanSingleton _ _)), S.gamIdentity_5 ok _ g (submoduleSubfield_16 _) (Nat.succ_le_succ hi),
      ← S.gamIdentity_16 ok (hj β) (addGt_26 hE β y) hi]
    refine congrArg _ (funext fun ω => ?_)
    have h0 := congrFun (hg β false) ω
    have h1 := congrFun (hg β true) ω
    simp only [isHomogeneousIdentity, formEqSym, mulEqMvPolynomial, finsuppEqCoord, moveVar, Function.comp_apply, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Bool.toNat_false, Bool.toNat_true] at h0 h1 ⊢
    rw [polynomialIdentityIdentity_2 (hj β), polynomialIdentityIdentity (hj β), h0, h1]
  · rw [move β _ (.inl (submoduleFgSpanSingleton _ _)), S.gamIdentity_5 ok _ g submoduleSubfield_19 (Nat.succ_le_succ hi), aevalIdentity_50]
    exact S.gamIdentity_16 ok (hj β) (addMonoidHomEvalAddMonoidHomGt hE β) hi

theorem exact (n : ℕ) : ValuationSubringMvPolynomial (S.gramEqDet (gam U) n) (weightInner p (gam U) (gam U)) :=
  ⟨ok.pos, ⟨_, _, S.lamInProof_3 ok.pf ok.le⟩, fun _ a hE => S.spanGeDigits ok.pf hE a,
    fun j E hj hE => S.detGtFromBlocks hU hI ok j E hj hE⟩

end PrimePowerFiltrationSystem
end ArithmeticProofFramework.PrimePowerModules
