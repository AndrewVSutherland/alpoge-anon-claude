import P.AbcRelativeForms.GrowthFunctionSizes.ArithmeticCondition
import P.NumberFieldAbc.DenominatorBounds.WittVector
import P.NumberFieldAbc.CharPElimination.ArithmeticSubmoduleMatrixCondition
import P.NumberFieldAbc.CharPElimination.SubmoduleDepToAddSubgroup
import P.NumberFieldAbc.CharPElimination.MemToAddSubgroupDep
import P.NumberFieldAbc.CharPElimination.ToAddSubgroupCastZero
import P.AbcPolynomialMethod.WittCoordinatePolynomials.MvPolynomialElimInr2
import P.AbcPolynomialMethod.WittCoordinatePolynomials.MulMemSpanSingletonMul2
import P.NumberFieldAbc.CharPElimination.Clear

section

noncomputable section
namespace Arithmetic.V.GrowthSteps
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic.WittVectorMethod.RationalPointInProof Arithmetic.V.DegreeOneTransfer Arithmetic.V.EffectiveForm.ModelProximityRelations
open Arithmetic.V.DegreeOneTransfer.MemMulMemMulInductionOnTheory

open Arithmetic.WittVectorMethod.CharPElimination in
private theorem denNumHjDep : BallEtaleSizedIteratesData :=
  denNum (primeCharP_10 arithmeticSubmoduleMatrix_11 castPosOut_2 systemInProof hjDep
    denNum_5 arithmeticSubmoduleMatrix_12 denNum_6 denNum_3 denNum_4 denNum_7)
    primeCharP_9 primeCharP_8 primeCharP_2 clear

private theorem denNum_12 (hGGIndepHspanHsize : BallEtaleSizedIteratesData) {n : ℕ} (N : ℕ) (hn : 0 < n) (k κ a b : ℕ)
    (hb : b = a * (N + κ + 2 * k + 1) + 1) (p : ℕ) [Fact p.Prime] (K α β σ : Type) [Field K]
    [CharP K p] [Finite α] [Finite β] (den : MvPolynomial α (WittVector p K))
    (num : β → MvPolynomial α (WittVector p K))
    (e : σ → α) (u : α) (τ : α ⊕ β → ℝ) (γ t₀ : ℝ) (hden : den.totalDegree ≤ N)
    (hnum : ∀ l, (num l).totalDegree ≤ N) (hEqInProof_34 : aevalIdentityInl p K n (β := β) den ≠ 0)
    (hτ : ∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) (hfam : MvPolynomialDenCondition p K n den num e u τ γ κ k) :
    SubmoduleDenCondition p K n den num e u τ (a * γ + t₀ * (((n * N + N + 1) * 1 : ℕ) : ℝ)) a a κ
      (n * (b - 1) + n + a) (b + n * N * b + (a + n) * N + a * k + (n * N + N + 1) * 1) := by
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  have hb1 : 1 ≤ b := by omega
  have hab : ∀ x : ℕ, x ≤ N + κ + 2 * k + 1 → a * x ≤ b := fun x hx =>
    hb ▸ (Nat.mul_le_mul_left a hx).trans (Nat.le_succ _)
  classical
  obtain ⟨m, P, R, A, h, hPR, listHeightLog, hhom, hY⟩ := hfam
  obtain ⟨hPull_12, -, -, hdiscInProof_3, -⟩ := hGGIndepHspanHsize p K n
  obtain ⟨T, hCoefficientNormDen_2, coefficientNormInProof, hNatDegreeIdentity_2, hCoefficientNormDen⟩ := hPull_12 α β den num N 1 hn one_pos hden hnum hEqInProof_34
  set k' : ℕ := b + n * N * b + (a + n) * N + a * k + (n * N + N + 1) * 1 with hk'
  set D := aevalIdentityInl p K n (β := β) den with denInProof_12
  set H : MatrixCoeffCarrier K n (α ⊕ β) := grpOver p _ K (rename (fun s => Sum.inl (e s)) h) with hPInProof_3
  set submoduleInProof_41 : MatrixCoeffCarrier K n (α ⊕ β) := aevalIdentityInl_2 p K n (β := β) u with hxb
  have ht₀ : 0 ≤ t₀ := (hτ (.inl u)).1.trans (hτ (.inl u)).2
  have honeImpl : ∀ l : α ⊕ β, 0 ≤ (1 : α ⊕ β → ℝ) l ∧ (1 : α ⊕ β → ℝ) l ≤ 1 :=
      fun _ => ⟨zero_le_one, le_rfl⟩
  have hD : D ∈ submoduleDep p (fun _ : α ⊕ β => n) K 1 N := denSubmoduleDep hn hden
  have hH : H ∈ submoduleDep p (fun _ : α ⊕ β => n) K 1 κ := by
    have h1 := grpOverMemSubmoduleDep (p := p) (K := K) (dep := fun _ : α ⊕ β => n) (fun _ => hn)
        (hhom.rename_isHomogeneous
      (f := fun s => (Sum.inl (e s) : α ⊕ β)))
    exact depIffSupport.2 fun c hc => le_of_eq (depIffSupport_2.1 h1 c hc)
  have hSubmoduleEqInl : submoduleInProof_41 ∈ submoduleDep p (fun _ : α ⊕ β => n) K 1 1 := submoduleDepMembership_3 hn (Sum.inl u : α ⊕ β)
  have hXMemSubmoduleDep : ∀ x : MatrixCoeffCarrier K n α, x ∈ submoduleDep p _ K 1 (a * k) →
      pull p K n Sum.inl x ∈ submoduleDep p (fun _ : α ⊕ β => n) K 1 (a * k) :=
    fun x hx => (hdiscInProof_3 Sum.inl Sum.inl_injective).1 1 _ x hx
  have ncardInProof_5 : ∀ x : MatrixCoeffCarrier K n (α ⊕ β), x ∈ submoduleDep p _ K 1 (a * k) → T x ∈ submoduleDep p _ K 1 k' := fun x hx =>
    qMemDep (hNatDegreeIdentity_2 1 1 _ x zero_le_one honeImpl hx) (by
      have h1 : a * k + (n * N + N + 1) * 1 ≤ k' := by rw [hk']; omega
      have h2 := (Nat.cast_le (α := ℝ)).2 h1
      push_cast at h2 ⊢
      linarith)
  let 𝒳 : Submodule K (MatrixCoeffCarrier K n (α ⊕ β)) :=
      Submodule.span K (Set.range fun f : Fin a → Fin m => T (∏ j, P (f j)))
  have hgen : ∀ f : Fin a → Fin m, T (∏ j, P (f j)) ∈ 𝒳 := fun f => Submodule.subset_span ⟨f, rfl⟩
  have hRelIdentity_5 : ∀ c : ℕ, maximalIdealIdentity p K n ((1 : ℕ) : ℝ) c (rel p K n den num) =
      submoduleInProof_15 p K n c (rel p K n den num) :=
    fun c => by simp only [maximalIdealIdentity, submoduleInProof_15, Nat.cast_one]
  refine ⟨𝒳, ?_, ?_, ?_, h, listHeightLog, hhom, ?_⟩
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨f, rfl⟩
    exact ncardInProof_5 _ (prodMemSubmoduleDep _ fun j => (hPR (f j)).2.1)
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨f, rfl⟩
    exact hNatDegreeIdentity_2 τ t₀ _ _ ht₀ hτ (prodMemSubmoduleDep _ fun j => (hPR (f j)).1)
  · have gen : ∀ f : Fin a → Fin m, ∃ B ∈ submoduleDep p (fun _ : α ⊕ β => n) K 1 k',
        D ^ (n * (b - 1) + n + a) * (T (∏ j, P (f j)) - submoduleInProof_41 ^ a * B) ∈
          submoduleInProof_15 p K n k' (rel p K n den num) * submoduleDep p _ K 1 k' := by
      intro f
      refine ⟨T (∏ j, R (f j)), ncardInProof_5 _ (prodMemSubmoduleDep _ fun j => (hPR (f j)).2.2.1), ?_⟩
      have hvan := evalConditionDen_2 (den := den) (num := num) (fun j => P (f j))
          (fun j => R (f j)) submoduleInProof_41
        fun j => (hPR (f j)).2.2.2.2
      have hdegImpl : ∏ j, P (f j) - submoduleInProof_41 ^ a * ∏ j, R (f j) ∈ submoduleDep p (fun _ : α ⊕ β => n) K 1 b := by
        refine sub_mem (qMemDep (prodMemSubmoduleDep _ fun j => (hPR (f j)).2.1) ?_)
          (qMemDep (mulMemDep (powMemDep hSubmoduleEqInl a)
              (prodMemSubmoduleDep _ fun j => (hPR (f j)).2.2.1)) ?_)
        · exact_mod_cast hab k (by omega)
        · have := hab (1 + k) (by omega)
          have h' : ((a * (1 + k) : ℕ) : ℝ) ≤ (b : ℝ) := by exact_mod_cast this
          push_cast at h' ⊢
          linarith [h']
      have hT := hCoefficientNormDen b _ hb1 hdegImpl hvan
      rw [hRelIdentity_5] at hT
      have sumCondition_5 : T (∏ j, P (f j) - submoduleInProof_41 ^ a * ∏ j, R (f j)) =
          T (∏ j, P (f j)) - submoduleInProof_41 ^ a * T (∏ j, R (f j)) := by
        rw [map_sub, hxb, pullInl, ← map_pow, hCoefficientNormDen_2]
      rw [sumCondition_5] at hT
      have hmul := mulMemDep_2 hT (powMemDep hD (n + a))
      have heq : D ^ (n * (b - 1)) * (T (∏ j, P (f j)) - submoduleInProof_41 ^ a * T (∏ j, R (f j))) * D ^ (n + a) =
          D ^ (n * (b - 1) + n + a) * (T (∏ j, P (f j)) - submoduleInProof_41 ^ a * T (∏ j, R (f j))) := by ring
      rw [heq] at hmul
      refine submoduleBound_11 _ (by rw [hk']; omega) ?_ hmul
      have h1 : b + n * N * b + (a + n) * N ≤ k' := by rw [hk']; omega
      have h2 := (Nat.cast_le (α := ℝ)).2 h1
      push_cast at h2 ⊢
      linarith
    intro Q hQ
    induction hQ using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨f, rfl⟩ := hx
      exact gen f
    | zero => exact ⟨0, zero_mem _, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨B₁, hB₁, h₁⟩ := hx
      obtain ⟨B₂, hB₂, h₂⟩ := hy
      refine ⟨B₁ + B₂, add_mem hB₁ hB₂, ?_⟩
      have e : D ^ (n * (b - 1) + n + a) * (x + y - submoduleInProof_41 ^ a * (B₁ + B₂)) =
          D ^ (n * (b - 1) + n + a) * (x - submoduleInProof_41 ^ a * B₁) + D ^ (n * (b - 1) + n + a) *
              (y - submoduleInProof_41 ^ a * B₂) := by ring
      rw [e]
      exact add_mem h₁ h₂
    | smul c x _ hx =>
      obtain ⟨B, hB, h₁⟩ := hx
      refine ⟨c • B, Submodule.smul_mem _ c hB, ?_⟩
      have e : D ^ (n * (b - 1) + n + a) * (c • x - submoduleInProof_41 ^ a * (c • B)) =
          c • (D ^ (n * (b - 1) + n + a) * (x - submoduleInProof_41 ^ a * B)) := by
        simp only [Algebra.smul_def]
        ring
      rw [e]
      exact Submodule.smul_mem _ c h₁
  · set Y : MatrixCoeffCarrier K n (α ⊕ β) := ∑ i, pull p K n Sum.inl (A i) * P i with hAlgebraMapEqAeval
    have hLamIdentity : Y ^ a = ∑ f : Fin a → Fin m, pull p K n Sum.inl (∏ j, A (f j)) * ∏ j, P (f j) := by
      rw [hAlgebraMapEqAeval, ← Fin.prod_const, Finset.prod_univ_sum (fun _ => Finset.univ)
        (fun _ i => pull p K n Sum.inl (A i) * P i), Fintype.piFinset_univ]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [Finset.prod_mul_distrib, map_prod]
    have hvan : EvalCondition p K n den num ((D * H) ^ a - Y ^ a) := evalConditionDen_3 a hY
    have hSubgroupZModEqSubmodule : Y ∈ submoduleDep p (fun _ : α ⊕ β => n) K 1 (k + k) :=
      Submodule.sum_mem _ fun i _ => mulMemDep
          ((hdiscInProof_3 Sum.inl Sum.inl_injective).1 1 _ _ (hPR i).2.2.2.1) (hPR i).2.1
    have hdegImpl : (D * H) ^ a - Y ^ a ∈ submoduleDep p (fun _ : α ⊕ β => n) K 1 b := by
      refine sub_mem (qMemDep (powMemDep (mulMemDep hD hH) a) ?_)
          (qMemDep (powMemDep hSubgroupZModEqSubmodule a) ?_)
      · exact_mod_cast hab (N + κ) (by omega)
      · exact_mod_cast hab (k + k) (by omega)
    have hT := hCoefficientNormDen b _ hb1 hdegImpl hvan
    rw [hRelIdentity_5] at hT
    have realInProof_52 : (D * H) ^ a = pull p K n Sum.inl
        (((mvPolynomialWittVector p K (aevalIdentity p (fun _ : α => n) K) den).coeff 0 ^ p ^ (n - 1) * grpOver p _ K
            (rename e h)) ^ a) := by
      rw [map_pow, map_mul, (hdiscInProof_3 Sum.inl Sum.inl_injective).2.2.2.1, rename_rename,
          ← denPull]
      rfl
    have hPowIdentity_47 : T ((D * H) ^ a) = (D * H) ^ a * D ^ (n * 1) := by
      conv_lhs => rw [← mul_one ((D * H) ^ a), realInProof_52, hCoefficientNormDen_2, coefficientNormInProof, ← realInProof_52]
    have hTY : T (Y ^ a) = ∑ f : Fin a → Fin m,
        pull p K n Sum.inl (∏ j, A (f j)) * T (∏ j, P (f j)) := by
      rw [hLamIdentity, map_sum]
      exact Finset.sum_congr rfl fun f _ => hCoefficientNormDen_2 _ _
    have heq : D ^ (n * (b - 1) + n + a) * H ^ a =
        D ^ (n * (b - 1)) * T ((D * H) ^ a - Y ^ a) +
          ∑ f : Fin a → Fin m, T (∏ j, P (f j)) *
              (D ^ (n * (b - 1)) * pull p K n Sum.inl (∏ j, A (f j))) := by
      rw [map_sub, hPowIdentity_47, hTY, mul_sub, Finset.mul_sum]
      have : ∑ f : Fin a → Fin m, D ^ (n * (b - 1)) *
          (pull p K n Sum.inl (∏ j, A (f j)) * T (∏ j, P (f j))) =
          ∑ f : Fin a → Fin m, T (∏ j, P (f j)) *
              (D ^ (n * (b - 1)) * pull p K n Sum.inl (∏ j, A (f j))) :=
        Finset.sum_congr rfl fun f _ => by ring
      rw [this]
      ring
    rw [heq]
    refine add_mem ?_ (Submodule.sum_mem _ fun f _ => ?_)
    · refine (mul_le_mul' le_sup_right le_rfl :
        submoduleInProof_15 p K n k' (rel p K n den num) * submoduleDep p _ K 1 k' ≤
            (𝒳 ⊔ submoduleInProof_15 p K n k' (rel p K n den num)) * _) ?_
      refine submoduleBound_11 _ (by rw [hk']; omega) ?_ hT
      have h1 : b + n * N * b ≤ k' := by rw [hk']; omega
      exact_mod_cast h1
    · refine Submodule.mul_mem_mul (le_sup_left (a := 𝒳) (hgen f)) ?_
      refine qMemDep (mulMemDep (powMemDep hD _)
          (hXMemSubmoduleDep _ (prodMemSubmoduleDep _ fun j => (hPR (f j)).2.2.2.1))) ?_
      have h1 : n * (b - 1) * N ≤ n * N * b := by
        rw [show n * (b - 1) * N = n * N * (b - 1) by ring]
        exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      have h3 : n * (b - 1) * N + a * k ≤ k' := by rw [hk']; omega
      have h2 := (Nat.cast_le (α := ℝ)).2 h3
      push_cast at h2 ⊢
      linarith

private theorem powBoundInProof_404 {A : ℕ} {G G' : ℕ → ℕ} (hG : MatrixTranslateIsSymmPhaseCases A G G') (x : ℕ) :
    (A + x + 2) ^ 9 ≤ G' x := by
  have hcastInProof : ∀ y, (A + y + 2) ^ (A + 10) ^ 2 ≤ G y := hG.1.2
  have hpos : (A + 10) ^ 2 ≠ 0 := by positivity
  have hidImpl : id ≤ G := fun y =>
    (Nat.le_add_left y A).trans ((Nat.le_succ _).trans ((Nat.le_succ _).trans
      ((Nat.le_self_pow hpos _).trans (hcastInProof y))))
  have h8Impl : x ≤ G^[8] x := Function.id_le_iterate_of_id_le hidImpl 8 x
  have h9Impl : G x ≤ G^[9] x := by
    rw [Function.iterate_succ_apply']
    exact hG.1.1 h8Impl
  have hexpImpl : 9 ≤ (A + 10) ^ 2 :=
    (by norm_num : 9 ≤ 10 ^ 2).trans (Nat.pow_le_pow_left (Nat.le_add_left 10 A) 2)
  calc (A + x + 2) ^ 9 ≤ (A + x + 2) ^ (A + 10) ^ 2 := Nat.pow_le_pow_right (by omega) hexpImpl
    _ ≤ G x := hcastInProof x
    _ ≤ G^[9] x := h9Impl
    _ ≤ G' x := hG.2 x

private theorem powBoundInProof_476 {S : ℕ} (hS : 2 ≤ S) :
    4 * S ^ 4 + 5 * S ^ 3 + 10 * S ^ 2 + 4 * S + 2 ≤ S ^ 9 := by
  have h1 : 1 ≤ S := by omega
  have h2 : S ≤ S ^ 2 := by nlinarith
  have h3 : S ^ 2 ≤ S ^ 3 := by nlinarith
  have h4 : S ^ 3 ≤ S ^ 4 := by nlinarith
  have h5 : 32 ≤ S ^ 5 := by
    calc 32 = 2 ^ 5 := by norm_num
      _ ≤ S ^ 5 := Nat.pow_le_pow_left hS 5
  have h9Impl : S ^ 9 = S ^ 4 * S ^ 5 := by ring
  have h4Impl : 1 ≤ S ^ 4 := by nlinarith
  rw [h9Impl]
  nlinarith

theorem HeightResidueShortCoversData.leTransPowBound : IntermediateFieldSubmoduleMatrixData PrimeCharPCondition_23 := by
  intro A G G' hG n N hn
  refine ⟨(n * N + N + 1) * 1, ?_, fun k κ a => ?_⟩
  · refine le_trans ?_ (powBoundInProof_404 hG (n + N))
    have hS : 2 ≤ A + (n + N) + 2 := by omega
    have hq := powBoundInProof_476 hS
    have hn' : n ≤ A + (n + N) + 2 := by omega
    have hN' : N ≤ A + (n + N) + 2 := by omega
    have hm : n * N ≤ (A + (n + N) + 2) ^ 2 := by
      rw [sq]
      exact Nat.mul_le_mul hn' hN'
    nlinarith
  refine ⟨n * (a * (N + κ + 2 * k + 1) + 1 - 1) + n + a,
    (a * (N + κ + 2 * k + 1) + 1) + n * N * (a * (N + κ + 2 * k + 1) + 1) + (a + n) * N + a * k +
      (n * N + N + 1) * 1, ?_, fun p _ K α β σ _ _ _ _ den num e u τ γ t₀ hden hnum hEqInProof_34 hτ hfam =>
      denNum_12 denNumHjDep N hn k κ a _ rfl p K α β σ den num e u τ γ t₀ hden hnum
        hEqInProof_34 hτ hfam⟩
  refine le_trans ?_ (powBoundInProof_404 hG (n + N + k + κ + a))
  set S := A + (n + N + k + κ + a) + 2 with hSdef
  have hS : 2 ≤ S := by omega
  have hnS : n ≤ S := by omega
  have hNS : N ≤ S := by omega
  have hkS : k ≤ S := by omega
  have hIntermediateFieldEqTop_4 : κ ≤ S := by omega
  have haS : a ≤ S := by omega
  rw [Nat.add_sub_cancel]
  calc n * (a * (N + κ + 2 * k + 1)) + n + a +
        ((a * (N + κ + 2 * k + 1) + 1) + n * N * (a * (N + κ + 2 * k + 1) + 1) + (a + n) * N +
          a * k + (n * N + N + 1) * 1)
      ≤ S * (S * (S + S + 2 * S + 1)) + S + S +
        ((S * (S + S + 2 * S + 1) + 1) + S * S * (S * (S + S + 2 * S + 1) + 1) + (S + S) * S +
          S * S + (S * S + S + 1) * 1) := by gcongr
    _ = 4 * S ^ 4 + 5 * S ^ 3 + 10 * S ^ 2 + 4 * S + 2 := by ring
    _ ≤ S ^ 9 := powBoundInProof_476 hS

end Arithmetic.V.GrowthSteps

end

end

section

noncomputable section
namespace Arithmetic.V.GrowthSteps
open AbcStatement NumberField Height MvPolynomial Module Arithmetic.V.EffectiveForm

private theorem mulHeightLeTotalWeight_3 {K : Type} [Field K] [AdmissibleAbsValues K] {ι : Type}
    (n : ι → ℤ) {M : ℝ} (hM : 1 ≤ M) (hn : ∀ i, ((n i).natAbs : ℝ) ≤ M) :
    mulHeight (fun i => (n i : K)) ≤ M ^ totalWeight K := by
  rcases eq_or_ne (fun i => (n i : K)) 0 with h | h
  · rw [h, mulHeight_zero]
    exact one_le_pow₀ hM
  have : Nonempty ι := ⟨(Function.ne_iff.mp h).choose⟩
  rw [mulHeight_eq h]
  have hExpBound_8 (v : AbsoluteValue K ℝ) : ⨆ i, v (n i : K) ≤ M := by
    refine ciSup_le fun i => ?_
    refine le_trans ?_ (hn i)
    obtain ⟨k, hk | hk⟩ := Int.eq_nat_or_neg (n i)
    · rw [hk, Int.cast_natCast, Int.natAbs_natCast]
      exact v.apply_nat_le_self k
    · rw [hk, Int.cast_neg, Int.cast_natCast, map_neg_eq_map, Int.natAbs_neg,
        Int.natAbs_natCast]
      exact v.apply_nat_le_self k
  have hnon (v : AdmissibleAbsValues.nonarchAbsVal (K := K)) : ⨆ i, v.val (n i : K) ≤ 1 := by
    refine ciSup_le fun i => ?_
    exact (AdmissibleAbsValues.isNonarchimedean _ v.prop).apply_intCast_le_one
      (by simp) (by simp) (fun x => map_neg_eq_map v.val x)
  have hsumInProof : (AdmissibleAbsValues.archAbsVal.map fun v : AbsoluteValue K ℝ =>
      ⨆ i, v (n i : K)).prod ≤ M ^ totalWeight K := by
    calc _ ≤ (AdmissibleAbsValues.archAbsVal.map fun _ : AbsoluteValue K ℝ => M).prod :=
          Multiset.prod_map_le_prod_map₀ _ _
            (fun v _ => Real.iSup_nonneg_of_nonnegHomClass v _) fun v _ => hExpBound_8 v
      _ = M ^ totalWeight K := by
          rw [Multiset.map_const', Multiset.prod_replicate]
          rfl
  have hAdmissibleAbsValuesEqBy : ∏ᶠ v : AdmissibleAbsValues.nonarchAbsVal (K := K), ⨆ i, v.val (n i : K) ≤ 1 := by
    by_cases hfin : (Function.mulSupport fun v : AdmissibleAbsValues.nonarchAbsVal (K := K) =>
        ⨆ i, v.val (n i : K)).Finite
    · rw [finprod_eq_prod _ hfin]
      exact Finset.prod_le_one₀ (fun v _ => Real.iSup_nonneg_of_nonnegHomClass v.val _)
        fun v _ => hnon v
    · rw [finprod_of_infinite_mulSupport hfin]
  have hM0Impl : 0 ≤ M ^ totalWeight K := by positivity
  calc _ ≤ M ^ totalWeight K * 1 := by
        gcongr
        · exact finprod_nonneg fun v => Real.iSup_nonneg_of_nonnegHomClass v.val _
    _ = M ^ totalWeight K := mul_one _

private theorem supportLeTotalDegree {ι : Type} {g : ℕ} {P : MvPolynomial ι ℤ} (hP : Bounded g P) :
    P.support.card ≤ 2 ^ g := by
  refine le_trans ?_ hP.2
  simpa using Finset.card_nsmul_le_sum P.support (fun m => (P.coeff m).natAbs) 1
    fun m hm => Int.natAbs_pos.mpr (mem_support_iff.mp hm)

private theorem coeffLeSupport {ι : Type} {g : ℕ} {P : MvPolynomial ι ℤ} (hP : Bounded g P)
    (m : ι →₀ ℕ) : (P.coeff m).natAbs ≤ 2 ^ g := by
  by_cases hm : m ∈ P.support
  · exact (Finset.single_le_sum (f := fun m => (P.coeff m).natAbs) (fun _ _ => Nat.zero_le _)
      hm).trans hP.2
  · rw [notMem_support_iff.mp hm]
    simp

private theorem prodEqPow_2 {K : Type} [CommMonoid K] (u : K) {n g : ℕ} (h : n ≤ g) :
    ∏ k : Fin g, (if (k : ℕ) < n then u else 1) = u ^ n := by
  rw [Fin.prod_univ_eq_prod_range (fun k => if k < n then u else 1) g, ← Finset.prod_filter]
  have hs : (Finset.range g).filter (· < n) = Finset.range n := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [hs, Finset.prod_const, Finset.card_range]

private theorem logHeightBound_28 {K : Type} [Field K] [AdmissibleAbsValues K] {ι : Type}
    [Fintype ι] (w : ι → K) {g : ℕ} (S : Finset (ι →₀ ℕ)) (hS : ∀ m ∈ S, ∀ l, m l ≤ g) :
    logHeight (fun m : S => ∏ l, w l ^ (m : ι →₀ ℕ) l) ≤ g * ∑ l, logHeight₁ (w l) := by
  classical
  let x : ι → Fin 2 → K := fun l => ![w l, 1]
  let y : (ι → Fin 2) → K := fun i => ∏ l, x l (i l)
  let f : S → Fin g → ι → Fin 2 := fun m k l => if (k : ℕ) < (m : ι →₀ ℕ) l then 0 else 1
  have hx : ∀ l, x l ≠ 0 := fun l => Function.ne_iff.mpr ⟨1, by simp [x]⟩
  have hy : y ≠ 0 := Function.ne_iff.mpr ⟨fun _ => 1, by simp [y, x]⟩
  have hz : (fun m : S => ∏ l, w l ^ (m : ι →₀ ℕ) l) =
      (fun I : Fin g → ι → Fin 2 => ∏ k, y (I k)) ∘ f := by
    funext m
    simp only [Function.comp_apply, y, f]
    rw [Finset.prod_comm]
    refine Finset.prod_congr rfl fun l _ => ?_
    rw [← prodEqPow_2 (w l) (hS m m.2 l)]
    refine Finset.prod_congr rfl fun k _ => ?_
    split_ifs <;> simp [x]
  have hY : logHeight y = ∑ l, logHeight₁ (w l) := by
    rw [logHeight_fun_prod_eq (x := x) hx]
    exact Finset.sum_congr rfl fun l _ => (logHeight₁_eq_logHeight (w l)).symm
  rw [hz]
  refine (logHeight_comp_le f _).trans (le_of_eq ?_)
  rw [logHeight_fun_prod_eq (x := fun _ : Fin g => y) fun _ => hy, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hY]

private theorem logHeightLeTotalWeight_4 {K : Type} [Field K] [AdmissibleAbsValues K] {ι : Type}
    [Fintype ι] (w : ι → K) {g : ℕ} {a b : MvPolynomial ι ℤ} (ha : Bounded g a)
    (hb : Bounded g b) :
    logHeight₁ (aeval w a / aeval w b) ≤
      totalWeight K * (2 * g + 1) + g * ∑ l, logHeight₁ (w l) := by
  classical
  let S := a.support ∪ b.support
  let P : Fin 2 → MvPolynomial ι ℤ := ![a, b]
  have hP : ∀ j, Bounded g (P j) := by
    intro j
    fin_cases j
    · exact ha
    · exact hb
  have errInProof_14 : ∀ j, (P j).support ⊆ S := by
    intro j
    fin_cases j
    · exact Finset.subset_union_left
    · exact Finset.subset_union_right
  let A : Fin 2 × S → K := fun q => (((P q.1).coeff (q.2 : ι →₀ ℕ) : ℤ) : K)
  let z : S → K := fun m => ∏ l, w l ^ (m : ι →₀ ℕ) l
  have hsum : ∀ j, aeval w (P j) = ∑ m : S, A (j, m) * z m := by
    intro j
    rw [show aeval w (P j) = ∑ m ∈ (P j).support, ((P j).coeff m : K) * ∏ l, w l ^ m l by
      simp [aeval_def, eval₂_eq']]
    rw [Finset.sum_subset (errInProof_14 j) fun m _ hm => by simp [notMem_support_iff.mp hm]]
    exact (Finset.sum_coe_sort S fun m => ((P j).coeff m : K) * ∏ l, w l ^ m l).symm
  have periodPair : ![aeval w a, aeval w b] = fun j => ∑ m : S, A (j, m) * z m := by
    funext j
    rw [← hsum j]
    fin_cases j <;> rfl
  have hdegImpl : ∀ m ∈ S, ∀ l, m l ≤ g := by
    intro m hm l
    rcases Finset.mem_union.mp hm with hm | hm
    · exact ((Finsupp.le_degree l m).trans (le_totalDegree hm)).trans ha.1
    · exact ((Finsupp.le_degree l m).trans (le_totalDegree hm)).trans hb.1
  have hLogIdentity_3 : Real.log 2 ≤ 1 := Real.log_two_lt_d9.le.trans (by norm_num)
  have hcard : (Nat.card S : ℝ) ≤ 2 ^ (g + 1) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    have := (Finset.card_union_le a.support b.support).trans
      (add_le_add (supportLeTotalDegree ha) (supportLeTotalDegree hb))
    rw [pow_succ]
    exact_mod_cast this.trans (by omega)
  have hLogBound_40 : Real.log (Nat.card S) ≤ g + 1 := by
    rcases (Nat.card S).eq_zero_or_pos with h0 | h0
    · rw [h0, Nat.cast_zero, Real.log_zero]
      positivity
    · calc Real.log (Nat.card S) ≤ Real.log (2 ^ (g + 1)) :=
            Real.log_le_log (by exact_mod_cast h0) hcard
        _ = (g + 1) * Real.log 2 := by rw [Real.log_pow]; push_cast; ring
        _ ≤ (g + 1) * 1 := by gcongr
        _ = g + 1 := mul_one _
  have hA : logHeight A ≤ totalWeight K * g := by
    have hM := mulHeightLeTotalWeight_3 (K := K) (fun q : Fin 2 × S => (P q.1).coeff (q.2 : ι →₀ ℕ))
      (M := 2 ^ g) (one_le_pow₀ (by norm_num)) fun q => by
        exact_mod_cast coeffLeSupport (hP q.1) q.2
    rw [logHeight_eq_log_mulHeight]
    calc Real.log (mulHeight A) ≤ Real.log ((2 ^ g) ^ totalWeight K) :=
          Real.log_le_log (mulHeight_pos A) hM
      _ = totalWeight K * (g * Real.log 2) := by rw [Real.log_pow, Real.log_pow]
      _ ≤ totalWeight K * (g * 1) := by gcongr
      _ = totalWeight K * g := by rw [mul_one]
  have hz := logHeightBound_28 w S hdegImpl
  have hw : (0 : ℝ) ≤ totalWeight K := Nat.cast_nonneg _
  rw [logHeight₁_div_eq_logHeight, periodPair]
  refine (logHeight_linearMap_apply_le A z).trans ?_
  nlinarith [mul_le_mul_of_nonneg_left hLogBound_40 hw]

private theorem addBound_240 {a : ℕ} {G G' : ℕ → ℕ} (h : MatrixTranslateIsSymmPhaseCases a G G') (b : ℕ) :
    2 * b + 1 ≤ G' b := by
  have hcastInProof (c : ℕ) : (c + 2) ^ 2 ≤ arithmeticInProof a c := by
    unfold arithmeticInProof
    calc (c + 2) ^ 2 ≤ (a + c + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      _ ≤ (a + c + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega) (by
        calc 2 ≤ 10 ^ 2 := by norm_num
          _ ≤ (a + 10) ^ 2 := Nat.pow_le_pow_left (by omega) 2)
  have hidImpl : id ≤ G := fun c => by
    have : c ≤ (c + 2) ^ 2 := by nlinarith
    exact this.trans ((hcastInProof c).trans (h.1.2 c))
  calc 2 * b + 1 ≤ (b + 2) ^ 2 := by nlinarith
    _ ≤ G b := (hcastInProof b).trans (h.1.2 b)
    _ ≤ G^[8] (G b) := Function.id_le_iterate_of_id_le hidImpl 8 (G b)
    _ = G^[9] b := (Function.iterate_succ_apply G 8 b).symm
    _ ≤ G' b := h.2 b

theorem HeightResidueShortCoversData.hstepAeval : IntermediateFieldSubmoduleMatrixData NumberFieldQuotOfSizeCondition := by
  intro a G G' hstepImpl g F ι _ _ _ w x ⟨p, q, hp, hq, hq0Impl, hx⟩
  have hXEqDivMulCancel : x = aeval w p / aeval w q :=
    eq_div_of_mul_eq hq0Impl (by rw [mul_comm, hx])
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  have hmainImpl := logHeightLeTotalWeight_4 w hp hq
  rw [totalWeight_eq_finrank, ← hXEqDivMulCancel] at hmainImpl
  have hK : (2 * g + 1 : ℝ) ≤ G' g := by exact_mod_cast addBound_240 hstepImpl g
  set H := ∑ l, logHeight₁ (w l) with hPInProof_3
  have hH : 0 ≤ H := Finset.sum_nonneg fun l _ => zero_le_logHeight₁ (w l)
  unfold ht
  rw [← Finset.sum_div, div_le_iff₀ hd]
  have he : (G' g : ℝ) * (1 + H / finrank ℚ F) * finrank ℚ F =
      G' g * finrank ℚ F + G' g * H := by
    field_simp
  rw [he]
  have hg : (g : ℝ) ≤ G' g := by linarith
  nlinarith [mul_le_mul_of_nonneg_left hK hd.le, mul_le_mul_of_nonneg_right hg hH]

end Arithmetic.V.GrowthSteps

end

end
