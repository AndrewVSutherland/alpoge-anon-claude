module
public import P.ResidueGeometry.FiltrationSystems.PolynomialIdentityIdentity
import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.Surjective
import P.Framework.PrimePowerFiltrations.EquivariantRules.Right
import P.Framework.PrimePowerFiltrations.GoodRuleTowers.SimpleFuncGeTendsto

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.InsertEraseMinSelfTheory
open RadialMetricAction ResidueGeometry
variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {D : PrimeDigitModel W} {γ γ' : ℝ → ℝ≥0}

theorem ptsLeEval (h : IsWindowRangeWeight p γ) : ∃ lam : ℝ≥0, ∀ μ, γ μ ≤ lam := by
  obtain ⟨lam, hlam⟩ := h.1.computableGtFactorial
  refine ⟨lam, fun μ => ?_⟩
  by_cases hμ : μ ∈ windowRange p
  · exact hlam μ ⟨by linarith [hμ.1], hμ.2.trans_le (half_le_self (by positivity))⟩
  · simp [h.2 μ hμ]

theorem sumGt_20 {Γ Δ σ : Type} [Fintype Γ] [AddCommGroup Γ] {x : (MixedSampleSpace → Γ) → W.M.F}
    {Z : MixedSampleSpace → Δ} {y : W.M.F} {s : Finset σ} {f : σ → Δ → Γ}
    (h : ∀ l ∈ s, IndepDistCondition 0 x Z (f l) y) : IndepDistCondition 0 x Z (fun z => ∑ l ∈ s, f l z) y := by
  classical
  induction s using Finset.induction_on with
  | empty => intro E _ _; simp
  | insert a s ha ih =>
    intro E hE hi
    obtain ⟨hEImpl, hi'⟩ := DependsOnIndATheory.shift hE hi (f a)
    simp only [Finset.sum_insert ha, ← add_assoc]
    rw [dist_le_zero.1 (ih (fun l hl => h l (Finset.mem_insert_of_mem hl)) _ hEImpl hi'),
      dist_le_zero.1 (h a (Finset.mem_insert_self a s) E hE hi), dist_self]

variable (S : PrimePowerFiltrationSystem D) [W.IsDense] {n i : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]
  {Z : σ → MixedSampleSpace → ZMod (p ^ n)} {j j' : σ → ℕ}

omit [W.IsDense] in
theorem coneInProof_11 (hγ : IsWindowRangeWeight p γ) (hi : i ≤ n) (E : MixedSampleSpace → ZMod (p ^ n)) :
    Cone (S.rangeEqTop n E) (S.G γ n i E) := .gen (Or.inl ⟨γ, i, hγ, hi, rfl⟩)
omit [W.IsDense] in
theorem coneInProof_25 (E : MixedSampleSpace → ZMod (p ^ n)) : Cone (S.rangeEqTop n E) (entropyFiltration W E) := .gen (Or.inr (Or.inr rfl))

variable (hZImpl : IsUniformLocal fun ω l => Z l ω)
include hZImpl

theorem matrixIdentity_448 {x y : σ → W.M.F} (hx : ∀ l, Cone (S.rangeEqTop n (Z l)) (x l))
    (hy : ∀ l, Cone (S.rangeEqTop n (Z l)) (y l)) :
    conePairing (boxSum Finset.univ x) (boxSum Finset.univ y) = ∑ l, conePairing (x l) (y l) := by
  obtain ⟨K, hK, mem, -, supportIdentity⟩ := S.matrixEqZero_5 hZImpl
  rw [hK.matrixIdentity_76 (fun l _ => mem l _ (hx l)) fun l _ => mem l _ (hy l)]
  exact Finset.sum_congr rfl fun l _ =>
    Finset.sum_eq_single l (fun k _ hk => supportIdentity l k _ _ (Ne.symm hk) (hx l) (hy k)) (by simp)

theorem matrixEqMin_8 (hγ : IsWindowRangeWeight p γ) (hγ' : IsWindowRangeWeight p γ') (hj : ∀ l, j l ≤ n) (hj' : ∀ l, j' l ≤ n) :
    conePairing (boxSum Finset.univ fun l => S.G γ n (j l) (Z l))
             (boxSum Finset.univ fun l => S.G γ' n (j' l) (Z l)) =
      weightInner p γ γ' * ∑ l, ((min (j l) (j' l) : ℕ) : ℝ) := by
  rw [matrixIdentity_448 S hZImpl (fun l => coneInProof_11 S hγ (hj l) _) (fun l => coneInProof_11 S hγ' (hj' l) _),
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => by
    rw [S.gram γ γ' n _ _ _ hγ hγ' (hj l) (hj' l) ((iffCardSubmoduleIndep.1 hZImpl).1 l), mul_comm]

theorem matrixEqSum_7 (hγ : IsWindowRangeWeight p γ) (hj : ∀ l, j l ≤ n) :
    conePairing (entropyFiltration W fun ω l => Z l ω) (boxSum Finset.univ fun l => S.G γ n (j l) (Z l)) =
      weightMass p γ * ∑ l, (j l : ℝ) := by
  rw [spanIdentity_18 hZImpl Finset.univ (by simp [funext_iff]),
    matrixIdentity_448 S hZImpl (fun l => coneInProof_25 S _) (fun l => coneInProof_11 S hγ (hj l) _), Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => by
    rw [S.matrixEqMul_2 hγ (hj l) ((iffCardSubmoduleIndep.1 hZImpl).1 l), mul_comm]

theorem spanGtSubmoduleMatrix (hγ : IsWindowRangeWeight p γ) (hj : ∀ l, j l ≤ n) :
    IsPolarToInvariants (boxSum Finset.univ fun l => S.G γ n (j l) (Z l)) ∧
      IsFixedByStabilizer (fun ω l => Z l ω) (boxSum Finset.univ fun l => S.G γ n (j l) (Z l)) := by
  obtain ⟨K, hK, mem, hN, -⟩ := S.matrixEqZero_5 hZImpl
  exact hN _ (hK.spanMembership fun l _ => mem l _ (coneInProof_11 S hγ (hj l) _))

theorem spanIdentity_60 (hγ : IsWindowRangeWeight p γ) (hj : ∀ l, j l ≤ n) {τ : Type} [Fintype τ] (e : τ ↪ σ)
    (h0 : ∀ l ∉ Set.range e, j l = 0) : (boxSum Finset.univ fun l => S.G γ n (j l) (Z l)) =
      boxSum Finset.univ fun k => S.G γ n (j (e k)) (Z (e k)) := by
  obtain ⟨K, hK, mem, -, -⟩ := S.matrixEqZero_5 hZImpl
  exact hK.spanIdentity_19 e (fun l => mem l _ (coneInProof_11 S hγ (hj l) _)) fun l hl => by
    rw [h0 l hl, S.valueEqZero_21 hγ ((iffCardSubmoduleIndep.1 hZImpl).1 l)]

theorem spanGt_7 (hγ : IsWindowRangeWeight p γ) (hj : ∀ l, j l ≤ n) (hi : i ≤ n) (l : σ) {c : ZMod (p ^ n)}
    (hc : (p : ZMod (p ^ n)) ^ (i - j l) ∣ c) : IndepDistCondition 0 (S.G γ n i) (fun ω l => Z l ω)
      (fun z => c * z l) (boxSum Finset.univ fun k => S.G γ n (j k) (Z k)) := by
  obtain ⟨χ, rfl⟩ := hc
  have hu := (iffCardSubmoduleIndep.1 hZImpl).1
  obtain ⟨K, hK, mem, hN, -⟩ := S.matrixEqZero_5 hZImpl
  have hs := fun k => mem k _ (coneInProof_11 S hγ (hj k) _)
  have of : IsDeterminedBy (Z l) fun ω l => Z l ω := fun _ _ h => congrFun h l
  rw [← Finset.insert_erase (Finset.mem_univ l),
    spanIdentity_4 hK (Finset.notMem_erase l _) fun k _ => hs k]
  refine IndepDistCondition.box (S.eqvReflSubmoduleMatrix hγ hi) (((S.eqvReflSubmoduleMatrix hγ (hj l)).eqv.aevalEqU (hu l)).mono of)
    (hN _ (hK.spanMembership fun k _ => hs k)).2 fun E hE hi' => ?_
  dsimp only
  rw [S.submoduleZMod_25 hγ hi (hj l) (by omega : i ≤ j l + (i - j l)) χ E (Z l)
    (indepIff.2 ⟨hE, hu l, hi'.mono (DependsOnIndATheory.submoduleInjectiveSubmodule E) of⟩), dist_self]

theorem mulLeMatrix_4 (hγ : IsWindowRangeWeight p γ) (hj : ∀ l, j l ≤ n) (hi : i ≤ n) {c : σ → ZMod (p ^ n)}
    (hc : ∀ l, (p : ZMod (p ^ n)) ^ (i - j l) ∣ c l) (hA : IsUniformLocal fun ω => ∑ l, c l * Z l ω) :
    i * weightInner p γ γ ≤ conePairing (S.G γ n i fun ω => ∑ l, c l * Z l ω)
      (boxSum Finset.univ fun l => S.G γ n (j l) (Z l)) := by
  obtain ⟨lam, hlam⟩ := ptsLeEval hγ
  have h := powLeMatrix (S.eqvReflSubmoduleMatrix hγ hi) (S.lamGt_2 hγ hlam hi) hZImpl.1
    (f := fun z => ∑ l, c l * z l) hA (spanGtSubmoduleMatrix S hZImpl hγ hj).2
    (sumGt_20 fun l _ => spanGt_7 S hZImpl hγ hj hi l (hc l))
  have sq := S.gram γ γ n i i _ hγ hγ hi hi hA
  rw [min_self, matrixEqPow] at sq
  rw [zero_mul, sub_zero] at h
  rw [← sq]
  exact h

end ArithmeticProofFramework.PrimePowerModules.InsertEraseMinSelfTheory
