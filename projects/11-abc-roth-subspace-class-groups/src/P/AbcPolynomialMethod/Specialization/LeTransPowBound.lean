import P.AbcPolynomialMethod.Specialization.ArithmeticCondition
import P.AbcPolynomialMethod.Specialization.ExistsPrimeCharP
import P.AbcPolynomialMethod.Specialization.AevalIdentityCof
import P.AbcPolynomialMethod.WittCoordinatePolynomials.HGGIndepHspanHsize

noncomputable section
namespace ExplicitBounds.NumberFieldAbc.GrowthSteps
open Arithmetic ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

private theorem denNumHjDep : SharpInequalityReduction.PrimeCharPCondition_47 := WittVectorCharPTheory.hGGIndepHspanHsize

private theorem denNum_12 (hGGIndepHspanHsize : SharpInequalityReduction.PrimeCharPCondition_47) {n : ℕ} (N : ℕ) (hn : 0 < n) (k κ a b
    : ℕ)
    (hb : b = a * (N + κ + 2 * k + 1) + 1) (p : ℕ) [Fact p.Prime] (K α β σ : Type) [Field K]
    [CharP K p] [Finite α] [Finite β] (den : MvPolynomial α (WittVector p K))
    (num : β → MvPolynomial α (WittVector p K))
    (e : σ → α) (u : α) (τ : α ⊕ β → ℝ) (γ t₀ : ℝ) (hden : den.totalDegree ≤ N)
    (hnum : ∀ l, (num l).totalDegree ≤ N) (hEqInProof_34 : SharpInequalityReduction.aevalIdentityInl_4 p K n (β := β) den ≠ 0)
    (hτ : ∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) (hfam : AbcToolkit.AlgOfSizeQuotOfSizeCondition.SizedFibreCondition p K n den num e u τ γ κ k) :
    AbcToolkit.AlgOfSizeQuotOfSizeCondition.SubmoduleDenCondition p K n den num e u τ (a * γ + t₀ * (((n * N + N + 1) * 1 : ℕ) : ℝ)) a a κ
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
  set D := SharpInequalityReduction.aevalIdentityInl_4 p K n (β := β) den with denInProof_12
  set H : SharpInequalityReduction.ExplicitBoundsCarrier_2 K n (α ⊕ β) := grpOver p _ K (rename
      (fun s => Sum.inl (e s)) h) with hPInProof_3
  set submoduleInProof_41 : SharpInequalityReduction.ExplicitBoundsCarrier_2 K n (α ⊕ β) := SharpInequalityReduction.aevalIdentityInl_7 p K n (β := β) u with
      hxb
  have ht₀ : 0 ≤ t₀ := (hτ (.inl u)).1.trans (hτ (.inl u)).2
  have honeImpl : ∀ l : α ⊕ β, 0 ≤ (1 : α ⊕ β → ℝ) l ∧ (1 : α ⊕ β → ℝ) l ≤ 1 :=
      fun _ => ⟨zero_le_one, le_rfl⟩
  have hD : D ∈ submoduleDep p (fun _ : α ⊕ β => n) K 1 N := AbcToolkit.AlgOfSizeQuotOfSizeCondition.denSubmoduleDep hn hden
  have hH : H ∈ submoduleDep p (fun _ : α ⊕ β => n) K 1 κ := by
    have h1 := grpOverMemSubmoduleDep (p := p) (K := K) (dep := fun _ : α ⊕ β => n) (fun _ => hn)
      (hhom.rename_isHomogeneous (f := fun s => (Sum.inl (e s) : α ⊕ β)))
    exact depIffSupport.2 fun c hc => le_of_eq (depIffSupport_2.1 h1 c hc)
  have hSubmoduleEqInl : submoduleInProof_41 ∈ submoduleDep p
      (fun _ : α ⊕ β => n) K 1 1 := AbcToolkit.AlgOfSizeQuotOfSizeCondition.submoduleDepMembership_3 hn (Sum.inl u : α ⊕ β)
  have hXMemSubmoduleDep : ∀ x : SharpInequalityReduction.ExplicitBoundsCarrier_2 K n α, x ∈ submoduleDep p _ K 1 (a * k) →
      SharpInequalityReduction.preimageImpl p K n Sum.inl x ∈ submoduleDep p (fun _ : α ⊕ β => n) K 1 (a * k) :=
    fun x hx => (hdiscInProof_3 Sum.inl Sum.inl_injective).1 1 _ x hx
  have ncardInProof_5 : ∀ x : SharpInequalityReduction.ExplicitBoundsCarrier_2 K n (α ⊕ β), x ∈ submoduleDep p _ K 1 (a * k) → T x ∈ submoduleDep p _ K 1
      k' := fun x hx =>
    AbcToolkit.AlgOfSizeQuotOfSizeCondition.qMemDep (hNatDegreeIdentity_2 1 1 _ x zero_le_one honeImpl hx) (by
      have h1 : a * k + (n * N + N + 1) * 1 ≤ k' := by rw [hk']; omega
      have h2 := (Nat.cast_le (α := ℝ)).2 h1
      push_cast at h2 ⊢
      linarith)
  let 𝒳 : Submodule K (SharpInequalityReduction.ExplicitBoundsCarrier_2 K n (α ⊕ β)) :=
      Submodule.span K (Set.range fun f : Fin a → Fin m => T (∏ j, P (f j)))
  have hgen : ∀ f : Fin a → Fin m, T (∏ j, P (f j)) ∈ 𝒳 := fun f => Submodule.subset_span ⟨f, rfl⟩
  have hRelIdentity_5 : ∀ c : ℕ, SharpInequalityReduction.submoduleInProof_255 p K n ((1 : ℕ) : ℝ) c (SharpInequalityReduction.aevalIdentityInl_5 p K n
      den num) =
      submoduleInProof_15 p K n c (SharpInequalityReduction.aevalIdentityInl_5 p K n den num) :=
    fun c => by simp only [SharpInequalityReduction.submoduleInProof_255, submoduleInProof_15, Nat.cast_one]
  refine ⟨𝒳, ?_, ?_, ?_, h, listHeightLog, hhom, ?_⟩
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨f, rfl⟩
    exact ncardInProof_5 _ (AbcToolkit.AlgOfSizeQuotOfSizeCondition.prodMemSubmoduleDep _ fun j => (hPR (f j)).2.1)
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨f, rfl⟩
    exact hNatDegreeIdentity_2 τ t₀ _ _ ht₀ hτ (AbcToolkit.AlgOfSizeQuotOfSizeCondition.prodMemSubmoduleDep _ fun j => (hPR (f j)).1)
  · have gen : ∀ f : Fin a → Fin m, ∃ B ∈ submoduleDep p (fun _ : α ⊕ β => n) K 1 k',
        D ^ (n * (b - 1) + n + a) * (T (∏ j, P (f j)) - submoduleInProof_41 ^ a * B) ∈
          submoduleInProof_15 p K n k' (SharpInequalityReduction.aevalIdentityInl_5 p K n den num) * submoduleDep p _ K 1 k' := by
      intro f
      refine ⟨T (∏ j, R (f j)), ncardInProof_5 _ (AbcToolkit.AlgOfSizeQuotOfSizeCondition.prodMemSubmoduleDep _
          fun j => (hPR (f j)).2.2.1), ?_⟩
      have hvan := AbcToolkit.AlgOfSizeQuotOfSizeCondition.evalConditionDen_2 (den := den) (num := num) (fun j => P (f j))
          (fun j => R (f j)) submoduleInProof_41
        fun j => (hPR (f j)).2.2.2.2
      have hdegImpl : ∏ j, P (f j) - submoduleInProof_41 ^ a * ∏ j, R (f j) ∈ submoduleDep p (fun _ : α ⊕ β => n) K 1 b := by
        refine sub_mem (AbcToolkit.AlgOfSizeQuotOfSizeCondition.qMemDep (AbcToolkit.AlgOfSizeQuotOfSizeCondition.prodMemSubmoduleDep _
            fun j => (hPR (f j)).2.1) ?_)
          (AbcToolkit.AlgOfSizeQuotOfSizeCondition.qMemDep (mulMemDep (powMemDep hSubmoduleEqInl a)
              (AbcToolkit.AlgOfSizeQuotOfSizeCondition.prodMemSubmoduleDep _ fun j => (hPR (f j)).2.2.1)) ?_)
        · exact_mod_cast hab k (by omega)
        · have := hab (1 + k) (by omega)
          have h' : ((a * (1 + k) : ℕ) : ℝ) ≤ (b : ℝ) := by exact_mod_cast this
          push_cast at h' ⊢
          linarith [h']
      have hT := hCoefficientNormDen b _ hb1 hdegImpl hvan
      rw [hRelIdentity_5] at hT
      have sumCondition_5 : T (∏ j, P (f j) - submoduleInProof_41 ^ a * ∏ j, R (f j)) =
          T (∏ j, P (f j)) - submoduleInProof_41 ^ a * T (∏ j, R (f j)) := by
        rw [map_sub, hxb, AbcToolkit.AlgOfSizeQuotOfSizeCondition.pullInl, ← map_pow, hCoefficientNormDen_2]
      rw [sumCondition_5] at hT
      have hmul := AbcToolkit.AlgOfSizeQuotOfSizeCondition.mulMemDep_2 hT (powMemDep hD (n + a))
      have heq : D ^ (n * (b - 1)) * (T (∏ j, P (f j)) - submoduleInProof_41 ^ a * T (∏ j, R (f j))) * D ^ (n + a) =
          D ^ (n * (b - 1) + n + a) * (T (∏ j, P (f j)) - submoduleInProof_41 ^ a * T (∏ j, R (f j))) := by ring
      rw [heq] at hmul
      refine AbcToolkit.AlgOfSizeQuotOfSizeCondition.submoduleBound_11 _ (by rw [hk']; omega) ?_ hmul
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
  · set Y : SharpInequalityReduction.ExplicitBoundsCarrier_2 K n (α ⊕ β) := ∑ i, SharpInequalityReduction.preimageImpl p K n Sum.inl (A i) * P i
      with hAlgebraMapEqAeval
    have hLamIdentity : Y ^ a = ∑ f : Fin a → Fin m, SharpInequalityReduction.preimageImpl p K n Sum.inl (∏ j, A (f j)) * ∏ j, P
        (f j) := by
      rw [hAlgebraMapEqAeval, ← Fin.prod_const, Finset.prod_univ_sum (fun _ => Finset.univ)
        (fun _ i => SharpInequalityReduction.preimageImpl p K n Sum.inl (A i) * P i), Fintype.piFinset_univ]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [Finset.prod_mul_distrib, map_prod]
    have hvan : SharpInequalityReduction.InlDenCondition p K n den num ((D * H) ^ a - Y ^ a) :=
        AbcToolkit.AlgOfSizeQuotOfSizeCondition.evalConditionDen_3 a hY
    have hSubgroupZModEqSubmodule : Y ∈ submoduleDep p (fun _ : α ⊕ β => n) K 1 (k + k) :=
      Submodule.sum_mem _ fun i _ => mulMemDep
          ((hdiscInProof_3 Sum.inl Sum.inl_injective).1 1 _ _ (hPR i).2.2.2.1) (hPR i).2.1
    have hdegImpl : (D * H) ^ a - Y ^ a ∈ submoduleDep p (fun _ : α ⊕ β => n) K 1 b := by
      refine sub_mem (AbcToolkit.AlgOfSizeQuotOfSizeCondition.qMemDep (powMemDep (mulMemDep hD hH) a) ?_)
          (AbcToolkit.AlgOfSizeQuotOfSizeCondition.qMemDep (powMemDep hSubgroupZModEqSubmodule a) ?_)
      · exact_mod_cast hab (N + κ) (by omega)
      · exact_mod_cast hab (k + k) (by omega)
    have hT := hCoefficientNormDen b _ hb1 hdegImpl hvan
    rw [hRelIdentity_5] at hT
    have realInProof_52 : (D * H) ^ a = SharpInequalityReduction.preimageImpl p K n Sum.inl
        (((SharpInequalityReduction.mvPolynomialWittVector p K (aevalIdentity p (fun _ : α => n) K) den).coeff 0 ^ p ^ (n - 1) * grpOver p _ K
            (rename e h)) ^ a) := by
      rw [map_pow, map_mul, (hdiscInProof_3 Sum.inl Sum.inl_injective).2.2.2.1, rename_rename,
          ← AbcToolkit.AlgOfSizeQuotOfSizeCondition.denPull]
      rfl
    have hPowIdentity_47 : T ((D * H) ^ a) = (D * H) ^ a * D ^ (n * 1) := by
      conv_lhs => rw [← mul_one ((D * H) ^ a), realInProof_52, hCoefficientNormDen_2, coefficientNormInProof, ← realInProof_52]
    have hTY : T (Y ^ a) = ∑ f : Fin a → Fin m,
        SharpInequalityReduction.preimageImpl p K n Sum.inl (∏ j, A (f j)) * T (∏ j, P (f j)) := by
      rw [hLamIdentity, map_sum]
      exact Finset.sum_congr rfl fun f _ => hCoefficientNormDen_2 _ _
    have heq : D ^ (n * (b - 1) + n + a) * H ^ a =
        D ^ (n * (b - 1)) * T ((D * H) ^ a - Y ^ a) +
          ∑ f : Fin a → Fin m, T (∏ j, P (f j)) *
              (D ^ (n * (b - 1)) * SharpInequalityReduction.preimageImpl p K n Sum.inl (∏ j, A (f j))) := by
      rw [map_sub, hPowIdentity_47, hTY, mul_sub, Finset.mul_sum]
      have : ∑ f : Fin a → Fin m, D ^ (n * (b - 1)) *
          (SharpInequalityReduction.preimageImpl p K n Sum.inl (∏ j, A (f j)) * T (∏ j, P (f j))) = ∑ f : Fin a → Fin
              m,
              T (∏ j, P (f j)) * (D ^ (n * (b - 1)) * SharpInequalityReduction.preimageImpl p K n Sum.inl (∏ j, A (f
                  j))) :=
        Finset.sum_congr rfl fun f _ => by ring
      rw [this]
      ring
    rw [heq]
    refine add_mem ?_ (Submodule.sum_mem _ fun f _ => ?_)
    · refine (mul_le_mul' le_sup_right le_rfl :
        submoduleInProof_15 p K n k' (SharpInequalityReduction.aevalIdentityInl_5 p K n den num) * submoduleDep p _ K 1 k' ≤
        (𝒳 ⊔ submoduleInProof_15 p K n k' (SharpInequalityReduction.aevalIdentityInl_5 p K n den num)) * _) ?_
      refine AbcToolkit.AlgOfSizeQuotOfSizeCondition.submoduleBound_11 _ (by rw [hk']; omega) ?_ hT
      have h1 : b + n * N * b ≤ k' := by rw [hk']; omega
      exact_mod_cast h1
    · refine Submodule.mul_mem_mul (le_sup_left (a := 𝒳) (hgen f)) ?_
      refine AbcToolkit.AlgOfSizeQuotOfSizeCondition.qMemDep (mulMemDep (powMemDep hD _)
          (hXMemSubmoduleDep _ (AbcToolkit.AlgOfSizeQuotOfSizeCondition.prodMemSubmoduleDep _ fun j => (hPR (f j)).2.2.2.1))) ?_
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

theorem HeightResidueShortCoversData.leTransPowBound : IntermediateFieldSubmoduleMatrixData EffectiveFormSteps.PrimeCharPCondition_23 := by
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

end ExplicitBounds.NumberFieldAbc.GrowthSteps
