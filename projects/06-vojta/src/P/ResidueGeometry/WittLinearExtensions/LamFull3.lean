import P.ResidueGeometry.WittLinearExtensions.LamGamCondition

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModFibreTransportBotData
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction ArithmeticProofFramework.PrimePowerModules Arithmetic.AllDegreesForm
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure VectorModPow stableGLModPow basisVec ResidueGaussianGeometry PrimeDigitModel Core)

section Blocks
open ArithmeticProofFramework.ResidueGeometry
variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {Dg : PrimeDigitModel W} [W.IsDense] (S : PrimePowerFiltrationSystem Dg) {U : Set ℝ} {lam : ℝ≥0}
  (ok : SubringLamCondition p (gam U) lam)
include ok

private theorem gamIdentity_5 {m : ℕ} (ι : ℕ ↪ ℕ) (g : ResidueGeometry.mixedRenamingGroup) {a : VectorModPow p m} (ha : SubgroupZModFinrankIdentityCondition a) {i : ℕ}
    (hi : i ≤ m + 1) : g • S.wittVectorLow (gam U) lam ι (isHomogeneousMemAlgebraMap a i) = S.G (gam U) (m + 1) i (moveVar g (isHomogeneousIdentity ι a)) := by
  rw [S.lamEqWittVector (submoduleFgSpanSingleton a i), S.wittVectorEqAdd ok.pf ha hi, (S.eqvReflSubmoduleMatrix ok.pf hi).eqv g _ (lowDependsOn ha)]

private theorem matrixEqZero_51 {m m' : ℕ} {ι ι' : ℕ ↪ ℕ} (h : ∀ l l', ι l ≠ ι' l') {N : subringInProof_5 p m} {N' : subringInProof_5 p m'}
    (hN : ModulesCondition N) (hN' : ModulesCondition N') : conePairing (S.wittVectorLow (gam U) lam ι N) (S.wittVectorLow (gam U) lam ι' N') = 0 :=
  let ⟨_, _, on⟩ := S.lamRangeImage ok hN
  let ⟨_, _, hcovInProof⟩ := S.lamRangeImage ok hN'
  ResidueGeometry.matrixEqZero_6 (disjointInProof h _ _ _ _) (S.lamRangeImage ok hN).1 on hcovInProof

variable [NeZero p]

private theorem gamIdentity_16 {m n : ℕ} (hm : m < n) {L : MixedSampleSpace → ZMod (p ^ n)} (hL : IsUniformLocal fun ω (_ : Unit) => L ω)
    {i : Fin n} (hi : (i : ℕ) ≤ m) : S.G (gam U) (m + 1) (i + 1) (ResidueGeometry.lowDigits p (m + 1) ∘ L) =
      S.gramEqDet (gam U) n (fun _ : Unit => L) (Pi.single ((), i) 1) := by
  rw [S.finsuppIdentity_3 ok.pf hL, ← S.addIdentityFilterEq (Nat.succ_le_succ hi) hm]

private def gam_10 {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ] {j : σ → ℕ} {E : σ × Bool → MixedSampleSpace → ZMod (p ^ n)}
    (hj : ∀ β, j β < n) (hE : IsUniformLocal fun ω α => E α ω) (ι : σ → ℕ ↪ ℕ) (g : ResidueGeometry.mixedRenamingGroup)
    (sep : ∀ β β' l l', ι β l = ι β' l' → β = β')
    (hg : ∀ β b, moveVar g (ResidueGeometry.coordVar (p ^ (j β + 1)) (ι β (Bool.toNat b))) = ResidueGeometry.lowDigits p (j β + 1) ∘ E (β, b))
    (Ω : σ → FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)) (X : ∀ β, SubfieldActSubgroupZModModulesData (j β) (Ω β) (weightInner p (gam U) (gam U)))
    (φ : ∀ β, (Ω β).toSubmoduleSystem.Hom W.M.toSubmoduleSystem) (hφ : ∀ β, FiniteMassSubmoduleSystem.SubAppCondition (φ β))
    (e : ∀ β N, ModulesCondition N → FiniteMassSubmoduleSystem.mapFiltration (φ β) (hφ β Unit) ((X β).ζ N) = S.wittVectorLow (gam U) lam (ι β) N) :
    SubmoduleZModSubfieldModulesData (S.gramEqDet (gam U) n) (weightInner p (gam U) (gam U)) j E :=
  have val : ∀ β N, ModulesCondition N → FiniteMassSubmoduleSystem.mapFiltration ((W.act.hom g).comp (φ β)) (((hφ β).comp (W.rank_act g)) Unit) ((X β).ζ N) =
      g • S.wittVectorLow (gam U) lam (ι β) N := fun β N hN => by
    rw [← e β N hN]
    rfl
  { Ω := Ω, X := X, φ := fun β => (W.act.hom g).comp (φ β), logLeNatAbs := fun β => (hφ β).comp (W.rank_act g)
    supportIdentity := fun β β' N N' ne hN hN' => by
      rw [val β N hN, val β' N' hN', matrixIdentity_11]
      exact matrixEqZero_51 S ok (fun l l' e => ne (sep _ _ _ _ e)) hN hN'
    zMod_27 := fun β y i hi => by
      rw [val β _ (.inl (submoduleFgSpanSingleton _ _)), gamIdentity_5 S ok _ g (submoduleSubfield_16 _) (Nat.succ_le_succ hi),
        ← gamIdentity_16 S ok (hj β) (addGt_26 hE β y) hi]
      congr 1
      funext ω
      have Z := congrFun (hg β false) ω
      have X := congrFun (hg β true) ω
      simp only [Function.comp_apply, Bool.toNat_false, Bool.toNat_true] at Z X
      simp only [isHomogeneousIdentity, formEqSym, mulEqMvPolynomial, finsuppEqCoord, Function.comp_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        ResidueGeometry.polynomialIdentityIdentity_2 (hj β), ResidueGeometry.polynomialIdentityIdentity (hj β), Z, X]
    pairInProof := fun β i hi => by
      rw [val β _ (.inl (submoduleFgSpanSingleton _ _)), gamIdentity_5 S ok _ g submoduleSubfield_19 (Nat.succ_le_succ hi),
        ← gamIdentity_16 S ok (hj β) (addMonoidHomEvalAddMonoidHomGt hE β) hi, isHomogeneousIdentity, finsuppEqCoord, ← hg β true, Bool.toNat_true] }

end Blocks

section Action
variable {p : ℕ} [Fact p.Prime]

private theorem matrixFinrank_2 (z : WittVectorSubfieldCarrier p) : OrthonormalCondition (matrixFinrank z) := by
  refine linearIndependent_unique_iff.2 fun h => ?_
  have := congrFun h false
  simp [matrixFinrank] at this

private theorem linearIndependentUniqueIff {σ : Type} [Fintype σ] [DecidableEq σ] (β : σ) (z : WittVectorSubfieldCarrier p) :
    OrthonormalCondition (matrixInProof_177 β z) := by
  refine linearIndependent_unique_iff.2 fun h => ?_
  have := congrFun h (β, false)
  simp [matrixInProof_177] at this

private def comapEqValuation {σ : Type} [DecidableEq σ] (β : σ) : Matrix Bool (σ × Bool) ℤ :=
  fun b α => if α = (β, b) then 1 else 0

private theorem matrixFinrankCast {σ : Type} [Fintype σ] [DecidableEq σ] (β : σ) (z : WittVectorSubfieldCarrier p) :
    matrixFinrank z * (comapEqValuation β).map (Int.cast : ℤ → WittVectorSubfieldCarrier p) = matrixInProof_177 β z := by
  refine Matrix.ext fun u ⟨γ, b⟩ => ?_
  by_cases h : γ = β <;> cases b <;> simp [Matrix.mul_apply, matrixFinrank, matrixInProof_177, comapEqValuation, h]

private theorem zModIdentity_52 {σ : Type} [Fintype σ] [DecidableEq σ] {q : ℕ} (β : σ) (Z : σ × Bool → MixedSampleSpace → ZMod q)
    (b : Bool) (ω : MixedSampleSpace) : ∑ α, ((comapEqValuation β b α : ℤ) : ZMod q) * Z α ω = Z (β, b) ω := by
  simp [comapEqValuation]

end Action

theorem lamFull : LamGamCondition_5 := by
  intro p _ _ W _ Dg S U lam m hU hI ok full agree ackGt_2 ξ hξ σ _ _ j hj E hE
  obtain ⟨ι, g, sep, hg⟩ := pairwiseGtDisjoint hj hE
  choose Ω X φ hφ e using fun β => S.gamIdentity_4 hU hI ok (j β) (ι β)
  refine ⟨gam_10 S ok hj hE ι g sep hg Ω X φ hφ e, fun β z => ?_⟩
  obtain ⟨finiteIndexInProof, hAevalIffEval⟩ := full (j β)
  obtain ⟨c, hc⟩ := ackGt_2 (j β) finiteIndexInProof (ι β) (Ω β) (X β) (φ β) (hφ β) hAevalIffEval (e β) z
  have hZImpl : IsUniformLocal fun ω α => ResidueGeometry.lowDigits p (j β + 1) (E α ω) := polynomialIdentityGt hE fun _ => hj β
  have pairInProof_27 : IsUniformLocal fun ω b => ResidueGeometry.lowDigits p (j β + 1) (E (β, b) ω) :=
    hZImpl.comp (ResidueGeometry.cardEqFintypeCardCardSubtype (AddMonoidHom.pi fun b : Bool =>
      Pi.evalAddMonoidHom (fun _ : σ × Bool => ZMod (p ^ (j β + 1))) (β, b)) fun c =>
        ⟨fun α => if α.1 = β then c α.2 else 0, funext fun b => by simp⟩)
  have hnInProof : ∀ b ω, submoduleZMod_20 (isHomogeneousIdentity (ι β) (basisVec 0 : VectorModPow p (j β))) (isHomogeneousIdentity (ι β) (basisVec 1 : VectorModPow p (j β))) 0 b (g.1.symm ω) =
      ResidueGeometry.lowDigits p (j β + 1) (E (β, b) ω) := fun b ω => by
    have := congrFun (hg β b) ω
    cases b <;> simpa [submoduleZMod_20, isHomogeneousIdentity, ResidueGeometry.finsuppEqCoord] using this
  have hV0 : IsUniformLocal fun ω b => submoduleZMod_20 (isHomogeneousIdentity (ι β) (basisVec 0 : VectorModPow p (j β))) (isHomogeneousIdentity (ι β) (basisVec 1 : VectorModPow p (j β))) 0 b ω := by
    convert pairInProof_27.locInProof g⁻¹ using 1
    funext ω b
    simp [← hnInProof, Equiv.Perm.inv_def]
  have rhs : ξ E (matrixInProof_177 β z) (Pi.single ((), ⟨j β, hj β⟩) 1) =
      g • finiteIndexInProof (submoduleZMod_20 (isHomogeneousIdentity (ι β) (basisVec 0 : VectorModPow p (j β))) (isHomogeneousIdentity (ι β) (basisVec 1 : VectorModPow p (j β))) 0) (matrixFinrank z)
        (Pi.single ((), Fin.last (j β)) 1) := by
    calc ξ E (matrixInProof_177 β z) (Pi.single ((), ⟨j β, hj β⟩) 1)
        = finiteIndexInProof (fun α ω => ResidueGeometry.lowDigits p (j β + 1) (E α ω)) (matrixInProof_177 β z) (Pi.single ((), Fin.last (j β)) 1) :=
          (agree (j β) (hj β) ξ finiteIndexInProof hξ hAevalIffEval E (matrixInProof_177 β z) hE (linearIndependentUniqueIff β z) trivial).symm
      _ = finiteIndexInProof (fun α ω => ResidueGeometry.lowDigits p (j β + 1) (E α ω)) (matrixFinrank z * (comapEqValuation β).map (Int.cast : ℤ → WittVectorSubfieldCarrier p))
          (Pi.single ((), Fin.last (j β)) 1) := by rw [matrixFinrankCast]
      _ = finiteIndexInProof (fun b ω => ∑ α, ((comapEqValuation β b α : ℤ) : ZMod (p ^ (j β + 1))) * ResidueGeometry.lowDigits p (j β + 1) (E α ω))
          (matrixFinrank z) (Pi.single ((), Fin.last (j β)) 1) :=
          (hAevalIffEval.2.pull _ _ _ _ hZImpl (by convert pairInProof_27 using 1; funext ω b; exact zModIdentity_52 β (fun α ω => ResidueGeometry.lowDigits p (j β + 1) (E α ω)) b ω) (matrixFinrank_2 z)).symm
      _ = finiteIndexInProof (fun b => moveVar g (submoduleZMod_20 (isHomogeneousIdentity (ι β) (basisVec 0 : VectorModPow p (j β))) (isHomogeneousIdentity (ι β) (basisVec 1 : VectorModPow p (j β))) 0 b))
          (matrixFinrank z) (Pi.single ((), Fin.last (j β)) 1) := by
          congr 1
          funext b ω
          exact (zModIdentity_52 β (fun α ω => ResidueGeometry.lowDigits p (j β + 1) (E α ω)) b ω).trans (hnInProof b ω).symm
      _ = _ := (hAevalIffEval.2.zMod_5 _ _ _ g hV0 (matrixFinrank_2 z)).symm
  refine ⟨c, hc.mono fun D hD x hx => ?_⟩
  have isOpenMemTarget := (isHomogeneousIff (W.rank_act g)).2 (hD x hx)
  rw [isHomogeneousEqSubgroupSub (W.rank_act g), unitsIdentity _ _ (W.rank_act g)] at isOpenMemTarget
  beta_reduce
  rw [rhs]
  exact isOpenMemTarget

end Arithmetic.AllDegreesForm.ModFibreTransportBotData
