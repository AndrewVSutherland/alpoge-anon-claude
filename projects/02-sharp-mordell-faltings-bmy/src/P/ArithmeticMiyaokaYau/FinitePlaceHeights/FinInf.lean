import P.ArithmeticMiyaokaYau.FinitePlaceHeights.FinitePlaceInf

noncomputable section

namespace Arithmetic.Parshin.PluricanonicalDegree

open Module NumberField DynamicalSetting
open scoped Classical

namespace finInf_7

theorem leAntisymmCiSupLeNe {E κ : Type} [Field E] [Finite κ] (b : κ → E) (i₀ : κ) (h₀ : b i₀ ≠ 0)
    (w : E → ℝ) (hw0 : w 0 = 0) (hw : ∀ x, 0 ≤ w x) :
    ⨆ i, w (b i) = ⨆ j : {j // b j ≠ 0}, w (b j) := by
  have : Nonempty κ := ⟨i₀⟩
  have : Nonempty {j // b j ≠ 0} := ⟨⟨i₀, h₀⟩⟩
  refine le_antisymm (ciSup_le fun j => ?_) (ciSup_le fun j => Finite.le_ciSup_of_le j.1 le_rfl)
  rcases eq_or_ne (b j) 0 with h | h
  · rw [h, hw0]
    exact (hw _).trans (Finite.le_ciSup_of_le ⟨i₀, h₀⟩ le_rfl)
  · exact Finite.le_ciSup_of_le ⟨j, h⟩ le_rfl

theorem valueNonneg_412 {E : Type} [Field E] [NumberField E] (v : FinitePlace E) (x : E) :
    0 ≤ v x := by
  rcases eq_or_ne x 0 with rfl | h
  · simp
  · exact (FinitePlace.pos_iff.mpr h).le

theorem valueNonneg_447 {E : Type} [Field E] (v : InfinitePlace E) (x : E) : 0 ≤ v x := by
  rcases eq_or_ne x 0 with rfl | h
  · simp
  · exact (InfinitePlace.pos_iff.mpr h).le

theorem supportEqHeight {E κ : Type} [Field E] [NumberField E] [Finite κ] (b : κ → E) (hb : b ≠ 0) :
    (Function.support fun v : FinitePlace E => Real.log (⨆ i, v (b i))).Finite ∧
    ∑ v : InfinitePlace E, (v.mult : ℝ) * Real.log (⨆ i, v (b i)) +
      ∑ᶠ v : FinitePlace E, Real.log (⨆ i, v (b i)) = Height.logHeight b := by
  obtain ⟨i₀, h₀⟩ := Function.ne_iff.mp hb
  have : Nonempty κ := ⟨i₀⟩
  have : Nonempty {j // b j ≠ 0} := ⟨⟨i₀, h₀⟩⟩
  have hpf : ∀ v : FinitePlace E, 0 < ⨆ i, v (b i) := fun v =>
    (FinitePlace.pos_iff.mpr h₀).trans_le (Finite.le_ciSup_of_le i₀ le_rfl)
  have hpi : ∀ v : InfinitePlace E, 0 < ⨆ i, v (b i) := fun v =>
    (InfinitePlace.pos_iff.mpr h₀).trans_le (Finite.le_ciSup_of_le i₀ le_rfl)
  have heq : (fun v : FinitePlace E => ⨆ i, v (b i)) =
      fun v => ⨆ j : {j // b j ≠ 0}, v (b j) :=
    funext fun v => leAntisymmCiSupLeNe b i₀ h₀ (fun x => v x) (by simp) (valueNonneg_412 v)
  have hfin : (Function.mulSupport fun v : FinitePlace E => ⨆ i, v (b i)).Finite := by
    rw [heq]
    exact Function.HasFiniteMulSupport.iSup (f := fun (j : {j // b j ≠ 0}) (v : FinitePlace E) =>
      v (b j.1)) fun j => FinitePlace.hasFiniteMulSupport j.2
  have hsub : (Function.support fun v : FinitePlace E => Real.log (⨆ i, v (b i))) ⊆
      Function.mulSupport fun v : FinitePlace E => ⨆ i, v (b i) := by
    intro v hvImpl
    simp only [Function.mem_support, Function.mem_mulSupport] at hvImpl ⊢
    intro h1
    exact hvImpl (by rw [h1, Real.log_one])
  have hP : 0 < ∏ᶠ v : FinitePlace E, ⨆ i, v (b i) := by
    rw [finprod_eq_prod _ hfin]
    exact Finset.prod_pos fun v _ => hpf v
  refine ⟨hfin.subset hsub, ?_⟩
  rw [Height.logHeight_eq_log_mulHeight, NumberField.mulHeight_eq hb,
    Real.log_mul (Finset.prod_pos fun v _ => pow_pos (hpi v) _).ne' hP.ne',
    Real.log_prod (fun v _ => (pow_pos (hpi v) _).ne'), Real.log_finprod hpf]
  simp only [Real.log_pow]

theorem maxIdentity_30 {ι : Type} [Finite ι] (f : ι → ℝ) (g : Option ι → ℝ)
    (hn : g none = 1) (hs : ∀ i, g (some i) = f i) : ⨆ o, g o = max 1 (⨆ i, f i) := by
  refine le_antisymm (ciSup_le fun o => ?_) (max_le ?_ ?_)
  · cases o with
    | none => rw [hn]; exact le_max_left _ _
    | some i => rw [hs]; exact (Finite.le_ciSup_of_le i le_rfl).trans (le_max_right _ _)
  · exact Finite.le_ciSup_of_le none hn.ge
  · rcases isEmpty_or_nonempty ι with hι | hι
    · rw [Real.iSup_of_isEmpty]
      exact zero_le_one.trans (Finite.le_ciSup_of_le none hn.ge)
    · exact ciSup_le fun i => Finite.le_ciSup_of_le (some i) (hs i).ge

end finInf_7

theorem finInf_7 : ArithmeticCondition_236 := by
  intro hrel E _ _ _ T ι _ a ha
  choose c hc using ha
  obtain rfl : a = fun i => up (c i) := funext fun i => (hc i).symm
  have hfi : ∀ v (i : ι), T.fin v (up (c i)) = v (c i) := fun v i => T.evalEqZero_10 v (c i)
  have hinImpl : ∀ v (i : ι), T.inf v (up (c i)) = v (c i) := fun v i => T.inf_eq v (c i)
  let c' : Option ι → E := fun o => o.elim 1 c
  have hValueNonneg_36 : c' ≠ 0 := fun h => one_ne_zero (congrFun h none)
  have hElimIdentity_31 : (fun o : Option ι => o.elim 1 fun i => up (c i)) = fun o => up (c' o) := by
    funext o; cases o <;> simp [c']
  have hfo : ∀ v : FinitePlace E, ⨆ o, v (c' o) = max 1 (⨆ i, v (c i)) := fun v =>
    finInf_7.maxIdentity_30 _ _ (by simp [c']) (fun i => by simp [c'])
  have inlInProof_59 : ∀ v : InfinitePlace E, ⨆ o, v (c' o) = max 1 (⨆ i, v (c i)) := fun v =>
    finInf_7.maxIdentity_30 _ _ (by simp [c']) (fun i => by simp [c'])
  obtain ⟨hS', hEImpl⟩ := finInf_7.supportEqHeight c' hValueNonneg_36
  simp only [hfo, inlInProof_59] at hS' hEImpl
  refine ⟨fun ha0 => ?_, ?_, ?_⟩
  · have hc0 : c ≠ 0 := fun h => ha0 (by funext i; simp [h])
    obtain ⟨hS, hE⟩ := finInf_7.supportEqHeight c hc0
    refine ⟨by simpa only [hfi] using hS, ?_⟩
    simp only [Ext.disjointUnionImpl, hfi, hinImpl]
    rw [hE, hrel E ι c]
  · simpa only [hfi] using hS'
  · simp only [Ext.disjointUnionImpl, hfi, hinImpl, ht]
    rw [hElimIdentity_31, ← hrel E (Option ι) c', ← hEImpl]

end Arithmetic.Parshin.PluricanonicalDegree
