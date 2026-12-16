module
public import P.EffectiveVojtaInequality.DegreeOneTransfer.EffectiveFormLiftCondition
public import P.EffectiveVojtaInequality.DegreeOneCharPStep.WittVector

@[expose] public section

noncomputable section
namespace Arithmetic.V.EffectiveForm.ModelProximityRelations
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic.WittVectorMethod.RationalPointInProof Arithmetic.V.DegreeOneTransfer
open Arithmetic.V.DegreeOneTransfer.MemMulMemMulInductionOnTheory

private theorem primeCharP_18 (hGGIndepHspanHsize : BallEtaleSizedIteratesData) {n N : ℕ} (hn : 0 < n) (k κ a b : ℕ)
    (hb : b = a * (N + κ + 2 * k + 1) + 1) : ∀ (p : ℕ) [Fact p.Prime] (K α β σ : Type) [Field K]
    [CharP K p] [Finite α] [Finite β] (den : MvPolynomial α (WittVector p K))
    (num : β → MvPolynomial α (WittVector p K)) (e : σ → α) (u : α) (τ : α ⊕ β → ℝ) (γ t₀ : ℝ),
    den.totalDegree ≤ N → (∀ l, (num l).totalDegree ≤ N) → aevalIdentityInl p K n (β := β) den ≠ 0 →
    (∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) → MvPolynomialDenCondition p K n den num e u τ γ κ k →
    SubmoduleDenCondition p K n den num e u τ (a * γ + t₀ * (((n * N + N + 1) * 1 : ℕ) : ℝ)) a a κ
      (n * (b - 1) + n + a) (b + n * N * b + (a + n) * N + a * k + (n * N + N + 1) * 1) := by
  intro p _ K α β σ _ _ _ _ den num e u τ γ t₀ hden hnum hEqInProof_34 hτ hfam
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
      (hhom.rename_isHomogeneous (f := fun s => (Sum.inl (e s) : α ⊕ β)))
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
      submoduleInProof_15 p K n c (rel p K n den num) := fun c => by simp only [maximalIdealIdentity, submoduleInProof_15, Nat.cast_one]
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
        (fun j => R (f j)) submoduleInProof_41 fun j => (hPR (f j)).2.2.2.2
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
      have heq : D ^ (n * (b - 1)) * (T (∏ j, P (f j)) - submoduleInProof_41 ^ a * T (∏ j, R (f j))) *
          D ^ (n + a) =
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
          D ^ (n * (b - 1) + n + a) * (x - submoduleInProof_41 ^ a * B₁) +
            D ^ (n * (b - 1) + n + a) * (y - submoduleInProof_41 ^ a * B₂) := by ring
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
      Submodule.sum_mem _ fun i _ =>
        mulMemDep ((hdiscInProof_3 Sum.inl Sum.inl_injective).1 1 _ _ (hPR i).2.2.2.1) (hPR i).2.1
    have hdegImpl : (D * H) ^ a - Y ^ a ∈ submoduleDep p (fun _ : α ⊕ β => n) K 1 b := by
      refine sub_mem (qMemDep (powMemDep (mulMemDep hD hH) a) ?_)
        (qMemDep (powMemDep hSubgroupZModEqSubmodule a) ?_)
      · exact_mod_cast hab (N + κ) (by omega)
      · exact_mod_cast hab (k + k) (by omega)
    have hT := hCoefficientNormDen b _ hb1 hdegImpl hvan
    rw [hRelIdentity_5] at hT
    have realInProof_52 : (D * H) ^ a = pull p K n Sum.inl
        (((mvPolynomialWittVector p K (aevalIdentity p (fun _ : α => n) K) den).coeff 0 ^ p ^ (n - 1) *
          grpOver p _ K (rename e h)) ^ a) := by
      rw [map_pow, map_mul, (hdiscInProof_3 Sum.inl Sum.inl_injective).2.2.2.1, rename_rename,
        ← denPull]
      rfl
    have hPowIdentity_47 : T ((D * H) ^ a) = (D * H) ^ a * D ^ (n * 1) := by
      conv_lhs => rw [← mul_one ((D * H) ^ a), realInProof_52, hCoefficientNormDen_2, coefficientNormInProof, ← realInProof_52]
    have hTY : T (Y ^ a) =
        ∑ f : Fin a → Fin m, pull p K n Sum.inl (∏ j, A (f j)) * T (∏ j, P (f j)) := by
      rw [hLamIdentity, map_sum]
      exact Finset.sum_congr rfl fun f _ => hCoefficientNormDen_2 _ _
    have heq : D ^ (n * (b - 1) + n + a) * H ^ a =
        D ^ (n * (b - 1)) * T ((D * H) ^ a - Y ^ a) +
          ∑ f : Fin a → Fin m,
            T (∏ j, P (f j)) * (D ^ (n * (b - 1)) * pull p K n Sum.inl (∏ j, A (f j))) := by
      rw [map_sub, hPowIdentity_47, hTY, mul_sub, Finset.mul_sum]
      have : ∑ f : Fin a → Fin m,
            D ^ (n * (b - 1)) * (pull p K n Sum.inl (∏ j, A (f j)) * T (∏ j, P (f j))) =
          ∑ f : Fin a → Fin m,
            T (∏ j, P (f j)) * (D ^ (n * (b - 1)) * pull p K n Sum.inl (∏ j, A (f j))) :=
        Finset.sum_congr rfl fun f _ => by ring
      rw [this]
      ring
    rw [heq]
    refine add_mem ?_ (Submodule.sum_mem _ fun f _ => ?_)
    · refine (mul_le_mul' le_sup_right le_rfl : submoduleInProof_15 p K n k' (rel p K n den num) *
        submoduleDep p _ K 1 k' ≤ (𝒳 ⊔ submoduleInProof_15 p K n k' (rel p K n den num)) * _) ?_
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

private theorem powBoundInProof_1755 {G G' : ℕ → ℕ} (hG : Lift G G') (s : ℕ) :
    (s + 2) ^ 6 ≤ G' s := by
  obtain ⟨⟨-, hpowImpl⟩, hlift⟩ := hG
  have hidImpl : id ≤ G := fun x => show x ≤ G x from
    ((Nat.le_self_pow (by omega) (x + 2)).trans' (by omega)).trans (hpowImpl x)
  have hstepImpl : G (G s) ≤ G' s := by
    have h : G^[99] s = G^[97] (G^[2] s) := by rw [← Function.iterate_add_apply]
    exact (Function.id_le_iterate_of_id_le hidImpl 97 (G^[2] s)).trans (h ▸ hlift s)
  have hsq : 4 ≤ G s :=
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ (s + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      _ ≤ (s + 2) ^ (s + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ G s := hpowImpl s
  calc (s + 2) ^ 6 ≤ (G s + 2) ^ 6 := Nat.pow_le_pow_left (Nat.add_le_add_right (hidImpl s) 2) _
    _ ≤ (G s + 2) ^ (G s + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G (G s) := hpowImpl _
    _ ≤ G' s := hstepImpl

theorem liftCondition_31 : LiftCondition_84 := by
  intro hGGIndepHspanHsize G G' hG n N hn
  refine ⟨(n * N + N + 1) * 1, ?_, fun k κ a => ⟨n * (a * (N + κ + 2 * k + 1) + 1 - 1) + n + a,
    a * (N + κ + 2 * k + 1) + 1 + n * N * (a * (N + κ + 2 * k + 1) + 1) + (a + n) * N + a * k +
      (n * N + N + 1) * 1, ?_, fun p _ K α β σ _ _ _ _ =>
      primeCharP_18 (N := N) hGGIndepHspanHsize hn k κ a _ rfl p K α β σ⟩⟩
  · calc (n * N + N + 1) * 1 ≤ (n * N + N + 1) * 1 + (n ^ 2 + n * N + N ^ 2 + 4 * n + 3 * N + 3) :=
          Nat.le_add_right _ _
      _ = (n + N + 2) ^ 2 := by ring
      _ ≤ (n + N + 2) ^ 6 := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ G' (n + N) := powBoundInProof_1755 hG _
  · obtain ⟨s, hs⟩ : ∃ s, s = n + N + k + κ + a := ⟨_, rfl⟩
    rw [Nat.add_sub_cancel, ← hs]
    calc _ ≤ s * (s * (2 * s + 1)) + s + s + (s * (2 * s + 1) + 1 +
          s * s * (s * (2 * s + 1) + 1) + (s + s) * s + s * s + (s * s + s + 1) * 1) := by
          gcongr
          all_goals omega
      _ ≤ _ + (s ^ 6 + 12 * s ^ 5 + 58 * s ^ 4 + 157 * s ^ 3 + 232 * s ^ 2 + 188 * s + 62) :=
          Nat.le_add_right _ _
      _ = (s + 2) ^ 6 := by ring
      _ ≤ G' s := powBoundInProof_1755 hG _

end Arithmetic.V.EffectiveForm.ModelProximityRelations
