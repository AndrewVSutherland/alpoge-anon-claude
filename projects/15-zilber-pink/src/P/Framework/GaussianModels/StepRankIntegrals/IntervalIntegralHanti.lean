module

public import P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.MatrixUnfold

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
namespace SupCommLeSupOfLeLeftTheory
open SubmoduleSystem SubmoduleSystem.Sub

theorem integralLeMul_3 {h g : ℝ → ℝ} (hh : Integrable h) (hg : Antitone g)
    (g0Impl : ∀ a, 0 ≤ g a)
    {c δ : ℝ} (hδ : 0 ≤ δ) (h₁ : ∀ a, a ≤ c → h a ≤ 0) (h₂ : ∀ a, c < a → h a ≤ g (a - δ) - g a) :
    ∫ a, h a ≤ δ * g (c - δ) := by
  have hbdImpl : ∀ T, c ≤ T → ∫ a in c..T, h a ≤ δ * g (c - δ) := fun T hT => by
    have hgs : IntervalIntegrable (fun a => g (a - δ)) volume c T :=
      (hg.comp_monotone fun _ _ hab => sub_le_sub_right hab δ).intervalIntegrable
    refine (intervalIntegral.integral_mono_on_of_le_Ioo hT hh.intervalIntegrable
      (hgs.sub hg.intervalIntegrable) fun a ha => h₂ a ha.1).trans ?_
    rw [intervalIntegral.integral_sub hgs hg.intervalIntegrable,
      intervalIntegral.integral_comp_sub_right g δ,
      intervalIntegral.integral_interval_sub_interval_comm hg.intervalIntegrable
        hg.intervalIntegrable hg.intervalIntegrable]
    have h1 := intervalIntegral.integral_mono_on (μ := volume) (sub_le_self c hδ)
      hg.intervalIntegrable intervalIntegrable_const fun a (ha : a ∈ Set.Icc (c - δ) c) => hg ha.1
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_sub_cancel] at h1
    linarith [intervalIntegral.integral_nonneg (μ := volume) (sub_le_self T hδ) fun a _ => g0Impl a]
  rw [← integral_add_compl (s := Set.Iic c) measurableSet_Iic hh, Set.compl_Iic]
  linarith [setIntegral_nonpos (μ := volume) measurableSet_Iic h₁, le_of_tendsto
    (intervalIntegral_tendsto_integral_Ioi c hh.integrableOn tendsto_id)
    (Filter.eventually_atTop.2 ⟨c, hbdImpl⟩)]
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} {ρ κ : Type} [Fintype ρ] [Fintype κ]

def subInProof_19 (v : Matrix ρ κ ℤ) (y : κ → M.F) (β : κ → ℝ) (a : ℝ) : M.Sub ρ :=
  isUnitGtElim (intMatrixCast K v) fun i => (y i).step (a - β i)

theorem stepIdentity_12 (v : Matrix ρ κ ℤ) (y : κ → M.F) (β : κ → ℝ) (a : ℝ) :
    stepCard v y β a = FiniteMassSubmoduleSystem.rank (subInProof_19 v y β a) - if a < 0 then (Fintype.card ρ : ℝ) else 0 := by
  unfold stepCard subInProof_19
  rw [submoduleSystemIdentity_5]
theorem antitoneInProof_9 (v : Matrix ρ κ ℤ) (y : κ → M.F) (β : κ → ℝ) : Antitone (subInProof_19 v y β) := by
  exact fun a a' haaImpl => iSupMonoLe _ fun i => (y i).anti (by linarith)
theorem stepBoundInProof_18 (v : Matrix ρ κ ℤ) (y : κ → M.F) (β : κ → ℝ) (a : ℝ) (i : κ) :
    ((y i).step (a - β i)).columnImage (fun j => (v j i : K)) ≤ subInProof_19 v y β a := by
  exact scalarColumnImageBound_2 (M := M.toSubmoduleSystem) (intMatrixCast K v) (fun i => (y i).step (a - β i)) i
theorem expLePow [DecidableEq ρ] (hm : M.mass = 1) {v : Matrix ρ κ ℤ} (hvImpl : GaussianRealCondition v)
    {y : κ → M.F}
    {β sh : κ → ℝ} (hsh : ∀ β', jd v y β + ∑ i, sh i * (β' i - β i) ≤ jd v y β') (k : κ) {g : ℝ → ℝ}
    (hg : Antitone g) (g0Impl : ∀ a, 0 ≤ g a) {c δ : ℝ} (hδ : 0 < δ)
    (h₁ : ∀ a, a ≤ c → ((y k).step (a - δ - β k)).columnImage (fun j => (v j k : K)) ≤ subInProof_19 v y β a)
    (h₂ : ∀ a, c < a → FiniteMassSubmoduleSystem.rank (M := M)
      (subInProof_19 v y β a ⊔ ((y k).step (a - δ - β k)).columnImage fun j => (v j k : K)) -
      FiniteMassSubmoduleSystem.rank (subInProof_19 v y β a) ≤ g (a - δ) - g a) : sh k ≤ g (c - δ) := by
  classical
  obtain ⟨β', hβ'⟩ : ∃ β' : κ → ℝ, β' = β + Pi.single k δ := ⟨_, rfl⟩
  have hs : ∀ a, FiniteMassSubmoduleSystem.rank (subInProof_19 v y β' a) ≤
      FiniteMassSubmoduleSystem.rank (subInProof_19 v y β a ⊔ ((y k).step (a - δ - β k)).columnImage fun j => (v j k : K)) := fun a =>
    FiniteMassSubmoduleSystem.strictMono_rank.monotone <| atomBound fun i => by
      by_cases hi : i = k
      · rw [hi, show a - β' k = a - δ - β k by rw [hβ', Pi.add_apply, Pi.single_eq_same]; ring]
        exact le_sup_right
      · rw [show β' i = β i by simp [hβ', hi]]
        exact (stepBoundInProof_18 v y β a i).trans le_sup_left
  have hi := integralLeMul_3
    ((integrableInProof_2 hm hvImpl y β').sub (integrableInProof_2 hm hvImpl y β)) hg g0Impl hδ.le
    (fun a ha => by
      have := hs a
      rw [sup_eq_left.2 (h₁ a ha)] at this
      simp only [Pi.sub_apply, stepIdentity_12]; linarith)
    (fun a ha => by simp only [Pi.sub_apply, stepIdentity_12]; linarith [hs a, h₂ a ha])
  rw [integral_sub' (integrableInProof_2 hm hvImpl y β') (integrableInProof_2 hm hvImpl y β)] at hi
  have := hsh β'
  rw [show ∑ i, sh i * (β' i - β i) = sh k * δ by simp [hβ', Pi.single_apply, mul_ite]] at this
  unfold jd at this
  exact le_of_mul_le_mul_right (by linarith) hδ
structure MatrixSubStepIntervalIntegralData [DecidableEq ρ] {n : ℕ} (y : ρ → M.F) (b : ρ → ℝ) (v : Matrix ρ (Fin n) ℤ)
    (S : ℕ → M.Sub ρ) : Prop where
  zero : S 0 = isUnitGtElim 1 fun j => (y j).step (b j)
  succ : ∀ i : Fin n, S (i + 1) = S i ⊔ columnImage (fun j => (v j i : K)) ⊤
  last : S n = ⊤

def elimInProof_74 (n : ℕ) (y : ρ → M.F) (ξ : ℝ≥0) : ρ ⊕ Fin n → M.F := Sum.elim (fun j => ξ • y j) fun _ => 0

def rootInProof (n : ℕ) (b : ρ → ℝ) (ξ ϑ : ℝ) : ρ ⊕ Fin n → ℝ :=
  Sum.elim (fun j => -(ξ * b j)) fun i => -(ϑ * ((i : ℕ) + 1))

omit [Fintype ρ] [Fintype κ] in
theorem matrixFromCols_2 [DecidableEq ρ] (v : Matrix ρ κ ℤ) :
    GaussianRealCondition (Matrix.fromCols (1 : Matrix ρ ρ ℤ) v) := by
  exact fun j => ⟨.inl j, fun j' => by simp [Matrix.one_apply]⟩
omit [Fintype ρ] [Fintype κ] in
theorem matrixIdentity_419 [DecidableEq ρ] (v : Matrix ρ κ ℤ) (j : ρ) :
    (fun j' => ((Matrix.fromCols (1 : Matrix ρ ρ ℤ) v j' (.inl j) : ℤ) : K)) =
      fun j' => (1 : Matrix ρ ρ K) j' j := by
  funext j'
  simp [Matrix.one_apply]
namespace MatrixSubStepIntervalIntegralData
variable [DecidableEq ρ] {n : ℕ} {y : ρ → M.F} {b : ρ → ℝ} {v : Matrix ρ (Fin n) ℤ}
  {S : ℕ → M.Sub ρ}
  (h : MatrixSubStepIntervalIntegralData y b v S) {ξ : ℝ≥0} (hξ : ξ ≠ 0) {ϑ : ℝ} (hValuePos_4 : 0 < ϑ)
include h

theorem addLePow_9 (i : Fin n) : S i ≤ S (i + 1) := by
  rw [h.succ i]; exact le_sup_left
theorem mono {i k : ℕ} (hik : i ≤ k) (hk : k ≤ n) : S i ≤ S k := by
  induction k, hik using Nat.le_induction with
  | base => exact le_rfl
  | succ m _ ih => exact (ih (by omega)).trans (h.addLePow_9 ⟨m, by omega⟩)
theorem scalarColumnImageLeAdd (i : Fin n) : columnImage (fun j => (v j i : K)) ⊤ ≤ S (i + 1) := by
  rw [h.succ i]; exact le_sup_right
theorem elimEqCard_2 (hm : M.mass = 1) :
    ∑ k, Sum.elim (fun j => FiniteMassSubmoduleSystem.rank ((y j).step (b j)))
      (fun i : Fin n => FiniteMassSubmoduleSystem.rank (S (i + 1)) - FiniteMassSubmoduleSystem.rank (S i)) k = Fintype.card ρ := by
  have e := Finset.sum_range_sub (fun i => FiniteMassSubmoduleSystem.rank (S i)) n
  rw [h.last, FiniteMassSubmoduleSystem.rank_top_eq_card_mul_mass, hm, mul_one, h.zero, matrixUnfold, ← Fin.sum_univ_eq_sum_range] at e
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  linarith
include hξ hValuePos_4

theorem matrixBound_67 {k : ℕ} (hk : k ≤ n) {a : ℝ} (ha : a ≤ -(ϑ * k)) :
    S k ≤ subInProof_19 (Matrix.fromCols 1 v) (elimInProof_74 n y ξ) (rootInProof n b ξ ϑ) a := by
  induction k with
  | zero =>
    refine h.zero.le.trans (atomBound fun j => ?_)
    have hj := stepBoundInProof_18 (Matrix.fromCols 1 v) (elimInProof_74 n y ξ) (rootInProof n b ξ ϑ) a (.inl j)
    rw [matrixIdentity_419] at hj
    simp only [elimInProof_74, rootInProof, Sum.elim_inl, L2Filtration.stepBoundInProof hξ] at hj
    refine (scalarColumnImageInclusion _ ((y j).anti ?_)).trans hj
    rw [div_le_iff₀ (mod_cast pos_iff_ne_zero.2 hξ)]
    linarith [show a ≤ 0 by simpa using ha]
  | succ m ih =>
    have hm' : m < n := by omega
    refine (h.succ ⟨m, hm'⟩).le.trans
      (sup_le (ih (by omega) (ha.trans (by push_cast; linarith))) ?_)
    have hc := stepBoundInProof_18 (Matrix.fromCols 1 v) (elimInProof_74 n y ξ) (rootInProof n b ξ ϑ) a (.inr ⟨m, hm'⟩)
    have hz : a - rootInProof n b ξ ϑ (.inr ⟨m, hm'⟩) ≤ 0 := by
      simp only [rootInProof, Sum.elim_inr, Fin.val_mk]; push_cast at ha; linarith
    rwa [show elimInProof_74 n y ξ (.inr ⟨m, hm'⟩) = 0 from rfl, L2Filtration.stepEqBot, if_pos hz] at hc
variable (hm : M.mass = 1) {sh : ρ ⊕ Fin n → ℝ}
  (hsh : ∀ β', jd (Matrix.fromCols 1 v) (elimInProof_74 n y ξ) (rootInProof n b ξ ϑ) +
      ∑ i, sh i * (β' i - rootInProof n b ξ ϑ i) ≤
    jd (Matrix.fromCols 1 v) (elimInProof_74 n y ξ) β')
include hm hsh

theorem inrLeAdd (i : Fin n) : sh (.inr i) ≤ FiniteMassSubmoduleSystem.rank (S (i + 1)) - FiniteMassSubmoduleSystem.rank (S i) := by
  have hD0 : 0 ≤ FiniteMassSubmoduleSystem.rank (S (i + 1)) - FiniteMassSubmoduleSystem.rank (S i) :=
    sub_nonneg.2 (FiniteMassSubmoduleSystem.strictMono_rank.monotone (h.addLePow_9 i))
  refine (expLePow
    (g := fun a => if a ≤ -(ϑ * ((i : ℕ) + 1)) then FiniteMassSubmoduleSystem.rank (S (i + 1)) - FiniteMassSubmoduleSystem.rank (S i) else 0)
    (c := -(ϑ * ((i : ℕ) + 1))) hm (matrixFromCols_2 v) hsh (.inr i)
    (fun a a' _ => by beta_reduce; split_ifs <;> linarith)
    (fun a => by beta_reduce; split_ifs <;> linarith)
    hValuePos_4 (fun a ha => (scalarColumnImageInclusion _ le_top).trans ((h.scalarColumnImageLeAdd i).trans
      (h.matrixBound_67 hξ hValuePos_4 (k := (i : ℕ) + 1) i.isLt (by push_cast; linarith)))) fun a ha => ?_).trans
    (by rw [if_pos (by linarith)])
  beta_reduce
  by_cases ha' : a ≤ -(ϑ * (i : ℕ))
  · rw [if_pos (by linarith), if_neg (not_le.2 ha)]
    exact (sub_le_sub_right
      (FiniteMassSubmoduleSystem.strictMono_rank.monotone (sup_le_sup_left (scalarColumnImageInclusion _ le_top) _)) _).trans
      ((subBound_21 (h.matrixBound_67 hξ hValuePos_4 i.isLt.le ha') (columnImage (fun j => (v j i : K)) ⊤)).trans_eq
        (by rw [← h.succ i, sub_zero]))
  · push_neg at ha'
    have hz : ¬ (a - ϑ - rootInProof n b ξ ϑ (.inr i) ≤ 0) := by
      simp only [rootInProof, Sum.elim_inr]; push_neg; linarith
    rw [if_neg (not_le.2 (by linarith)), if_neg (not_le.2 ha),
      show elimInProof_74 n y ξ (.inr i) = 0 from rfl, L2Filtration.stepEqBot, if_neg hz,
      sup_eq_left.2 ((scalarColumnImageInclusion _ bot_le).trans
        (stepBoundInProof_18 (Matrix.fromCols 1 v) (elimInProof_74 n y ξ) (rootInProof n b ξ ϑ) a (.inr i)))]
    simp
theorem inlLeStep (j : ρ) : sh (.inl j) ≤ FiniteMassSubmoduleSystem.rank ((y j).step (b j - (ϑ * n + 1) / ξ)) := by
  refine (expLePow (g := fun a => FiniteMassSubmoduleSystem.rank ((y j).step ((a - rootInProof n b ξ ϑ (.inl j)) / ξ)))
    (c := -(ϑ * n)) (δ := 1) hm (matrixFromCols_2 v) hsh (.inl j)
    (fun a a' haaImpl => FiniteMassSubmoduleSystem.strictMono_rank.monotone ((y j).anti (by gcongr)))
    (fun a => FiniteMassSubmoduleSystem.valueNonneg_5 _) one_pos
    (fun a ha => le_top.trans (h.last.symm.le.trans (h.matrixBound_67 hξ hValuePos_4 le_rfl ha)))
    fun a _ => ?_).trans
    (le_of_eq ?_)
  · have hb := stepBoundInProof_18 (Matrix.fromCols 1 v) (elimInProof_74 n y ξ) (rootInProof n b ξ ϑ) a (.inl j)
    simp only [elimInProof_74, Sum.elim_inl, L2Filtration.stepBoundInProof hξ] at hb ⊢
    exact scalarColumnImageLeSub _ ((y j).anti (by gcongr; linarith)) hb
  · congr 2
    simp only [rootInProof, Sum.elim_inl]
    field_simp
    ring
end MatrixSubStepIntervalIntegralData

theorem tendstoGtStep_10 (y : M.F) (b : ℝ) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun t : ℝ => FiniteMassSubmoduleSystem.rank (y.step (b - c / Real.exp t))) atTop
      (𝓝 (FiniteMassSubmoduleSystem.rank (y.step b))) := by
  have hanti : Antitone fun t : ℝ => y.step (b - c / Real.exp t) := fun s t hst =>
    y.anti (by gcongr)
  have e : ⨅ t : ℝ, y.step (b - c / Real.exp t) = y.step b := by
    refine le_antisymm ?_ (le_iInf fun t => y.anti (by linarith [div_pos hc (Real.exp_pos t)]))
    rw [y.left b]
    refine le_iInf₂ fun b' hb' => iInf_le_of_le (Real.log (c / (b - b'))) (y.anti ?_)
    rw [Real.exp_log (div_pos hc (sub_pos.2 hb')), div_div_cancel₀ hc.ne']
    linarith
  have := CompleteRankLattice.tendstoGtAtTop_6 hanti
  rwa [e] at this
end SupCommLeSupOfLeLeftTheory
end ArithmeticProofFramework
