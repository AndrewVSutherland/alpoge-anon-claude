module
public import P.ResidueGeometry.FiltrationSystems.SubmoduleZMod
import P.ResidueGeometry.FiltrationSystems.ExistsEtaleChart

@[expose] public section
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules
open ResidueGeometry
variable {p n : ℕ} [Fact p.Prime] {σ : Type} [Fintype σ] [DecidableEq σ]
  {E : σ × Bool → MixedSampleSpace → ZMod (p ^ n)}

theorem polynomialIdentityGt {τ : Type} [Fintype τ] [DecidableEq τ] {E : τ → MixedSampleSpace → ZMod (p ^ n)}
    (hE : IsUniformLocal fun ω α => E α ω) {k : τ → ℕ} (hk : ∀ α, k α ≤ n) :
    IsUniformLocal fun ω α => lowDigits p (k α) (E α ω) :=
  hE.comp <| cardEqFintypeCardCardSubtype (AddMonoidHom.mk' (fun (x : τ → ZMod (p ^ n)) α => lowDigits p (k α) (x α))
    fun _ _ => funext fun α => polynomialIdentityIdentity_2 (hk α) _ _) fun c => ⟨fun α => (c α).val, funext fun α => by
      simp [polynomialIdentityEqZMod (hk α)]⟩

theorem addGt_26 (hE : IsUniformLocal fun ω α => E α ω) (β : σ) (y : ZMod (p ^ n)) :
    IsUniformLocal fun ω (_ : Unit) => (E (β, false) + y • E (β, true)) ω :=
  hE.comp <| cardEqFintypeCardCardSubtype (AddMonoidHom.mk'
    (fun (x : σ × Bool → ZMod (p ^ n)) (_ : Unit) => x (β, false) + y • x (β, true))
    fun _ _ => funext fun _ => by simp only [Pi.add_apply, smul_add]; abel)
    fun c => ⟨Pi.single (β, false) (c ()), funext fun _ => by simp⟩

theorem addMonoidHomEvalAddMonoidHomGt (hE : IsUniformLocal fun ω α => E α ω) (β : σ) : IsUniformLocal fun ω (_ : Unit) => E (β, true) ω :=
  ((iffCardSubmoduleIndep.1 hE).1 (β, true)).comp (uniqueApplySymmApply (Equiv.funUnique Unit _).symm)

theorem pairwiseGtDisjoint {j : σ → ℕ} (hj : ∀ β, j β < n) (hE : IsUniformLocal fun ω α => E α ω) :
    ∃ (ι : σ → ℕ ↪ ℕ) (g : mixedRenamingGroup), (∀ β β' l l', ι β l = ι β' l' → β = β') ∧
      ∀ β b, moveVar g (coordVar (p ^ (j β + 1)) (ι β (Bool.toNat b))) = lowDigits p (j β + 1) ∘ E (β, b) := by
  let c := Fintype.equivFin σ
  have hc : ∀ {β β'}, (c β : ℕ) = c β' → β = β' := fun h => c.injective (Fin.ext h)
  let ι : σ → ℕ ↪ ℕ := fun β => ⟨Nat.pair (c β), fun _ _ h => (Nat.pair_eq_pair.1 h).2⟩
  let idx : σ × Bool ↪ ℕ := ⟨fun α => ι α.1 α.2.toNat, fun ⟨_, b⟩ ⟨_, b'⟩ h => by
    obtain ⟨h₁, h₂⟩ := Nat.pair_eq_pair.1 h; cases hc h₁; cases b <;> cases b' <;> simp_all⟩
  have names := Ultralimits.OfDiscreteFiniteIcoTheory.coordGt_3 (fun α : σ × Bool => p ^ (j α.1 + 1))
    (fun _ => (Fact.out : p.Prime).two_le.trans (Nat.le_self_pow (by omega) p)) idx
  have ackGt_2 := polynomialIdentityGt hE (k := fun α => j α.1 + 1) fun α => hj α.1
  obtain ⟨g, hg⟩ := conj' names.1 ackGt_2.1 (ExportDependsOnTheory.bothInProof names ackGt_2)
  exact ⟨ι, g, fun _ _ _ _ h => hc (Nat.pair_eq_pair.1 h).1,
    fun β b => funext fun ω => congrFun (congrFun hg ω) (β, b)⟩

omit [Fact p.Prime] in
theorem disjointInProof {ι ι' : ℕ ↪ ℕ} (h : ∀ l l', ι l ≠ ι' l') (q q' d d' : ℕ) :
    Disjoint (coordIndices q ι d) (coordIndices q' ι' d') :=
  Finset.disjoint_left.2 fun _ hx hx' => by
    obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨l', -, e⟩ := Finset.mem_image.1 hx'
    exact h l l' (congrArg Prod.snd e).symm

variable {m : ℕ}
theorem isUnitOneDFunLike {a : VectorModPow p m} {l : ℕ} (h : a l = 1) : SubgroupZModFinrankIdentityCondition a :=
  iffLinearIndependentUniqueIffVal.2 fun zero => by
    have := DFunLike.congr_fun zero l
    simp [reduceModP, h, digitAt, ZMod.val_one_eq_one_mod,
      Nat.mod_eq_of_lt (Nat.one_lt_pow m.succ_ne_zero (Fact.out : p.Prime).one_lt)] at this

theorem submoduleSubfield_16 (y : ZMod (p ^ (m + 1))) : SubgroupZModFinrankIdentityCondition (basisVec 0 + y • basisVec 1 : VectorModPow p m) :=
  isUnitOneDFunLike (l := 0) (by simp [basisVec])

theorem submoduleSubfield_19 : SubgroupZModFinrankIdentityCondition (basisVec 1 : VectorModPow p m) :=
  isUnitOneDFunLike (l := 1) (by simp [basisVec])

end ArithmeticProofFramework.PrimePowerModules
