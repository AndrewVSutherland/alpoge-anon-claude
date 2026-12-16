module
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.DirectedE

@[expose] public section

open Filter hiding map comap map_mono comap_mono comap_comap map_map
open Topology Polynomial
open scoped BigOperators
noncomputable section
namespace ArithmeticProofFramework
namespace BinaryForms
namespace ValCastSuccValSuccTheory
open SubmoduleSystem.Sub FiniteMassSubmoduleSystem ComapEqTruncTheory
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

private theorem submoduleSystemSubLe_10 {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] {s : Matrix μ κ K} {t : Matrix κ ι K}
    {u : Matrix μ ι K} {c : K} (hc : c ≠ 0) (h : s * t = c • u) (B : M.Sub ι) : B.map u ≤ (B.map t).map s := by
  rintro _ ⟨x, hx, rfl⟩
  rw [SubmoduleSystem.Sub.hIdentity, h]
  have : arithmeticAction M.W u x = c⁻¹ • arithmeticAction M.W (c • u) x := by rw [actIdentity, smul_smul, inv_mul_cancel₀ hc, one_smul]
  exact this ▸ Submodule.smul_mem _ _ ⟨x, hx, rfl⟩

theorem addIdentity_258 (p : K × K) (α β : K) (e : ℕ) :
    monomialRow p (e + 1) * linearMulMatrix α β e = (α * p.1 + β * p.2) • monomialRow p e := by
  ext _ ⟨j, hj⟩
  obtain ⟨k, rfl⟩ : ∃ k, e = j + 1 + k := ⟨e - j - 1, by omega⟩
  simp only [supportMonomialEqSucc, monomialRow, Fin.val_succ, Fin.val_castSucc, Matrix.smul_apply, smul_eq_mul]
  rw [show j + 1 + k + 1 - 1 - (j + 1) = k by omega, show j + 1 + k + 1 - 1 - j = k + 1 by omega,
    show j + 1 + k - 1 - j = k by omega]
  ring

theorem powIdentity_78 (c : K) (p : K × K) (e : ℕ) : monomialRow (c • p) e = c ^ (e - 1) • monomialRow p e := by
  ext _ ⟨i, hi⟩
  simp only [monomialRow, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_pow, Matrix.smul_apply]
  rw [← pow_sub_mul_pow c (show i ≤ e - 1 by omega)]
  ring

theorem comapSubmoduleEqBot_3 {α β : K} (h : (α, β) ≠ 0) (e : ℕ) : SubmoduleSystem.Sub.comap (linearMulMatrix α β e) (⊥ : M.Sub _) = ⊥ := by
  refine matrixIdentity_30 α β e ▸ submoduleSystemSub_5 (fun hq => h ?_) e 1 (natDegreeLeOne α β)
  exact Prod.ext (by simpa using congrArg (coeff · 1) hq) (by simpa using congrArg (coeff · 0) hq)

theorem valueNeZero_37 {p : K × K} (hp : p ≠ 0) : (p.2, -p.1) ≠ 0 := by
  simpa [Prod.ext_iff, and_comm] using hp

theorem comapSubmoduleEq {p : K × K} (hp : p ≠ 0) {e : ℕ} (A : M.Sub (Fin (e + 1))) :
    rank A = rank (M := M) (A.map (monomialRow p (e + 1))) + rank (M := M) (A.comap (linearMulMatrix p.2 (-p.1) e)) := by
  have hL := rank_eq_rank_map_add_rank_inf_ker (linearMulMatrix p.2 (-p.1) e) (A.comap (linearMulMatrix p.2 (-p.1) e))
  rw [comapSubmoduleEqBot_3 (valueNeZero_37 hp), inf_bot_eq, FiniteMassSubmoduleSystem.rank_bot, add_zero, SubmoduleSystem.Sub.comapSubmoduleEqSub, inf_comm,
    ← submoduleSystemSub_2 hp] at hL
  rw [hL]
  exact rank_eq_rank_map_add_rank_inf_ker _ A

theorem comapSubmoduleLeAdd {p : K × K} {α β : K} (h : α * p.1 + β * p.2 ≠ 0) {e : ℕ} (A : M.Sub (Fin (e + 1))) :
    (A.comap (linearMulMatrix α β e)).map (monomialRow p e) ≤ A.map (monomialRow p (e + 1)) :=
  (submoduleSystemSubLe_10 h (addIdentity_258 p α β e) _).trans (monoIdentity _ ((SubmoduleSystem.Sub.galoisConnectionSub_2 _).l_u_le A))

theorem depMemFinsupp_2 {a : GradedFamily M} (h : a.FamIsSaturatedCondition) {p : K × K} (hp : p ≠ 0) : Monotone fun e => (a e).map (monomialRow p e) := by
  refine monotone_nat_of_le_succ fun e => ?_
  obtain ⟨α, β, hαβ⟩ : ∃ α β : K, α * p.1 + β * p.2 ≠ 0 := by
    by_contra! H
    exact hp (Prod.ext (by simpa using H 1 0) (by simpa using H 0 1))
  exact (submoduleSystemSubLe_10 hαβ (addIdentity_258 p α β e) _).trans (monoIdentity _ (h α β e))

theorem addNeZero_14 {s s' : OnePoint K} (h : s' ≠ s) : (homogeneousCoords s).2 * (homogeneousCoords s').1 + -(homogeneousCoords s).1 * (homogeneousCoords s').2 ≠ 0 := by
  induction s using OnePoint.rec <;> induction s' using OnePoint.rec <;> simp_all [homogeneousCoords, ← sub_eq_add_neg, sub_eq_zero]

theorem addNeZero_2 {α β : K} (h : (α, β) ≠ 0) :
    ∀ᶠ s : OnePoint K in cofinite, α * (homogeneousCoords s).1 + β * (homogeneousCoords s).2 ≠ 0 := by
  refine eventually_cofinite.2 (Set.Subsingleton.finite fun s hs s' hs' => by_contra fun hNeInProof => h ?_)
  simp only [Set.mem_ofPred_eq, not_not] at hs hs'
  have hD := addNeZero_14 hNeInProof
  refine Prod.ext ((mul_eq_zero.1 ?_).resolve_right hD) ((mul_eq_zero.1 ?_).resolve_right hD)
  · linear_combination (homogeneousCoords s').2 * hs - (homogeneousCoords s).2 * hs'
  · linear_combination (homogeneousCoords s).1 * hs' - (homogeneousCoords s').1 * hs

private theorem matrixIdentity_1074 {α β : K} {q : K[X]} {m : ℕ} (hq : ConsDirectedCases q m) {e : ℕ} :
    polyMulMatrix ((C α * X + C β) * q) e (e + (m + 1)) = linearMulMatrix α β (e + m) * polyMulMatrix q e (e + m) := by
  rw [matrixIdentity_30, eIdentity_2 (e' := e + m) _ (by have := hq.minpolyBound; omega)]
  rfl

theorem ConsDirectedCases.subLeAdd_9 {q : K[X]} {m : ℕ} (h : ConsDirectedCases q m) (e : ℕ) :
    ∀ᶠ s : OnePoint K in cofinite, ∀ A : M.Sub (Fin (e + m)),
      (A.comap (polyMulMatrix q e (e + m))).map (monomialRow (homogeneousCoords s) e) ≤ A.map (monomialRow (homogeneousCoords s) (e + m)) := by
  induction h generalizing e with
  | one => simp [oneIdentity_11]
  | @cons α β h₀ q m hq ih =>
    refine ((ih e).and (addNeZero_2 h₀)).mono fun s ⟨hs, hl⟩ A => ?_
    rw [matrixIdentity_1074 hq, ← comapEqV]
    exact (hs _).trans (comapSubmoduleLeAdd hl A)

theorem cardIdentity_10 (T : Finset (OnePoint K)) : ∃ q, ConsDirectedCases q T.card ∧ ∀ e e', e' = e + T.card →
    ∀ A : M.Sub (Fin e'), rank A ≤ ∑ s ∈ T, rank (M := M) (A.map (monomialRow (homogeneousCoords s) e')) +
      rank (M := M) (A.comap (polyMulMatrix q e e')) := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨1, .one, fun e e' he A => by subst he; simp [oneIdentity_11]⟩
  | @insert s T hs ih =>
    obtain ⟨q, hq, H⟩ := ih
    rw [Finset.card_insert_of_notMem hs]
    refine ⟨_, hq.cons (valueNeZero_37 (valueNeZero_4 s)), fun e e' he A => ?_⟩
    subst he
    rw [Finset.sum_insert hs, comapSubmoduleEq (valueNeZero_4 s) (e := e + T.card) A, add_assoc (G := ℝ)]
    refine add_le_add le_rfl ((H e _ rfl _).trans (add_le_add (Finset.sum_le_sum fun t ht => ?_) ?_))
    · exact strictMono_rank.monotone (comapSubmoduleLeAdd (addNeZero_14 (ne_of_mem_of_not_mem ht hs)) A)
    · rw [comapEqV, ← matrixIdentity_1074 hq]

theorem valueEqZero_77 (A : M.Sub (Fin 0)) : rank A = 0 :=
  le_antisymm ((strictMono_rank.monotone le_top).trans (by simp [rank_top_eq_card_mul_mass])) ENNReal.toReal_nonneg

theorem rangeBound_14 (T : Finset (OnePoint K)) (A : M.Sub (Fin T.card)) :
    rank A ≤ ∑ s ∈ T, rank (M := M) (A.map (monomialRow (homogeneousCoords s) T.card)) := by
  obtain ⟨q, -, H⟩ := cardIdentity_10 (M := M) T
  simpa [valueEqZero_77] using H 0 _ (zero_add _).symm A

theorem infiniteOnePoint [Infinite K] {e : ℕ} {A : M.Sub (Fin e)} {ρ : ℝ}
    (h : ∀ᶠ s : OnePoint K in cofinite, rank (M := M) (A.map (monomialRow (homogeneousCoords s) e)) ≤ ρ) : rank A ≤ e * ρ := by
  have hi : {s | rank (M := M) (A.map (monomialRow (homogeneousCoords s) e)) ≤ ρ}.Infinite := by
    simpa [Set.compl_ofPred] using (eventually_cofinite.1 h).infinite_compl
  obtain ⟨T, hT, rfl⟩ := hi.exists_subset_card_eq e
  exact (rangeBound_14 T A).trans ((Finset.sum_le_sum fun s hs => hT hs).trans (by simp))

theorem famFilterUpwards [Infinite K] {a : GradedFamily M} (h : a.FamIsSaturatedCondition) {ρ : ℝ}
    (logHeightLeFinrank : ∀ s e, rank (M := M) ((a e).map (monomialRow (homogeneousCoords s) e)) ≤ ρ) (e : ℕ) : rank (a.famInProof_9 e) ≤ e * ρ := by
  rw [rootIffIdentity]
  exact subLeC (directedLeRootIff h e) fun x => infiniteOnePoint ((x.2.subLeAdd_9 e).mono
    fun s hs => (strictMono_rank.monotone (hs _)).trans (logHeightLeFinrank s _))

theorem tendstoCofinite {ι : Type} {f : ι → ℝ} {c : ℝ} (h₀ : ∀ i, 0 ≤ f i)
    (h : ∀ T : Finset ι, ∑ i ∈ T, f i ≤ c) : Tendsto f cofinite (𝓝 0) :=
  (summable_of_sum_le h₀ h).tendsto_cofinite_zero

theorem tendstoCofinite_2 {a : GradedFamily M} (h : a.FamIsSaturatedCondition) {ρ C : ℝ}
    (logHeightLeFinrank : ∀ s e, rank (M := M) ((a e).map (monomialRow (homogeneousCoords s) e)) ≤ ρ) (hlg : ∀ e : ℕ, e * ρ - C ≤ rank (a e)) :
    Tendsto (fun s => rank (M := M) (⨆ e, (a e).map (monomialRow (homogeneousCoords s) e))) cofinite (𝓝 ρ) := by
  have hV s := subLeC (M := M) (depMemFinsupp_2 h (valueNeZero_4 s)).directed_le (logHeightLeFinrank s)
  have hT (T : Finset (OnePoint K)) : ∑ s ∈ T, (ρ - rank (M := M) (⨆ e, (a e).map (monomialRow (homogeneousCoords s) e))) ≤ C := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    linarith [hlg T.card, (rangeBound_14 T (a T.card)).trans (Finset.sum_le_sum fun s _ =>
      strictMono_rank.monotone (le_iSup (fun e => (a e).map (monomialRow (homogeneousCoords s) e)) T.card))]
  simpa using (tendsto_const_nhds (x := ρ)).sub (tendstoCofinite (fun s => sub_nonneg.2 (hV s)) hT)

end ValCastSuccValSuccTheory
end BinaryForms
end ArithmeticProofFramework
