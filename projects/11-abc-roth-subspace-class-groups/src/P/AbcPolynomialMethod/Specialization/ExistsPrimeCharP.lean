import P.AbcPolynomialMethod.Specialization.GrpOverInr
import P.AbcPolynomialMethod.Specialization.PrimeCharP
import P.AbcPolynomialMethod.Specialization.GrpOverMemSubmoduleDep

noncomputable section

namespace ExplicitBounds.AbcToolkit.AlgOfSizeQuotOfSizeCondition

open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial
open ExplicitBounds.SharpInequalityReduction (ExplicitBoundsCarrier_2 InlDenCondition preimageImpl aevalIdentityInl_4 aevalIdentityInl_7 mvPolynomialWittVector
    aevalIdentityInl_5 submoduleInProof_255)

section Helpers

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ}

theorem qMemDep {ι : Type} {ω : ι → ℝ} {x y : ℝ} {A : ExplicitBoundsCarrier_2 K n ι}
    (h : A ∈ submoduleDep p _ K ω x) (hxy : x ≤ y) : A ∈ submoduleDep p _ K ω y :=
  depIffSupport.2 fun a ha => (depIffSupport.1 h a ha).trans hxy

theorem prodMemSubmoduleDep {ι : Type} {ω : ι → ℝ} {a : ℕ} {γ : ℝ} (A : Fin a → ExplicitBoundsCarrier_2 K n ι)
    (h : ∀ j, A j ∈ submoduleDep p _ K ω γ) : ∏ j, A j ∈ submoduleDep p _ K ω (a * γ) := by
  simpa using ExplicitBounds.DepFactTheory.prodMemDep Finset.univ A (fun _ => γ) fun j _ => h j

theorem mulMemDep_2 {ι : Type} {M : Submodule K (ExplicitBoundsCarrier_2 K n ι)} {c c' : ℝ}
    {x y : ExplicitBoundsCarrier_2 K n ι} (hx : x ∈ M * submoduleDep p _ K 1 c) (hy : y ∈ submoduleDep p _ K 1 c') :
    x * y ∈ M * submoduleDep p _ K 1 (c + c') := by
  induction hx using Submodule.mul_induction_on' with
  | mem_mul_mem m hm d hd => simpa only [mul_assoc] using Submodule.mul_mem_mul hm (mulMemDep hd hy)
  | add x _ z _ hx hz => simpa only [add_mul] using add_mem hx hz

theorem submoduleBound_11 {ι κ : Type} (r : Pt p κ (ExplicitBoundsCarrier_2 K n ι)) {b k : ℕ} {c c' : ℝ}
    (hb : b ≤ k) (hc : c ≤ c') :
    Arithmetic.submoduleInProof_15 p K n b r * submoduleDep p _ K 1 c ≤ Arithmetic.submoduleInProof_15 p K n k r * submoduleDep p _ K 1 c' :=
  mul_le_mul' (Submodule.map_mono (inf_le_inf_left _ fun _ h =>
    qMemDep h (by exact_mod_cast hb))) fun _ h => qMemDep h hc

private def isOfFinOrderEqValuationIdentity {ι : Type} (l : ι) (j : ℕ) (h : j < n) : elimInr fun _ : ι => n := ⟨(l, j), h⟩

theorem submoduleDepMembership_3 {ι : Type} (hn : 0 < n) (l : ι) :
    grpOverInr p K n l ∈ submoduleDep p _ K 1 1 := by
  have hu : (aevalIdentity p (fun _ : ι => n) K l).coeff 0 = (X (isOfFinOrderEqValuationIdentity l 0 hn) : ExplicitBoundsCarrier_2 K n ι) :=
    dite_eq_left hn
  rw [grpOverInr, hu, X_pow_eq_monomial]
  refine depIffSupport.2 fun a ha => ?_
  rw [Finset.mem_singleton.1 (support_monomial_subset ha), asIdealEqP, Finsupp.weight_apply,
    Finsupp.sum_single_index (by simp)]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [natDegreeBound, isOfFinOrderEqValuationIdentity, Pi.one_apply, nsmul_eq_mul, Nat.succ_sub_one]
  push_cast
  rw [pow_succ (p : ℝ) m]
  field_simp
  simp

omit [Fact p.Prime] in
private theorem aevalIdentityIdentity_53 {α β : Type} (a : α) (j : ℕ) :
    preimageImpl p K n (Sum.inl : α → α ⊕ β) ((aevalIdentity p (fun _ : α => n) K a).coeff j) =
      (aevalIdentity p (fun _ : α ⊕ β => n) K (.inl a)).coeff j := by
  by_cases h : j < n
  · have e : (aevalIdentity p (fun _ : α => n) K a).coeff j = X (isOfFinOrderEqValuationIdentity a j h) := dite_eq_left h
    rw [e, preimageImpl, ev, aeval_X]
    rfl
  · have e : (aevalIdentity p (fun _ : α => n) K a).coeff j = 0 := dite_eq_right h
    have e' : (aevalIdentity p (fun _ : α ⊕ β => n) K (.inl a)).coeff j = 0 := dite_eq_right h
    rw [e, e', map_zero]

theorem evalConditionDen_2 {α β : Type} {den : MvPolynomial α (WittVector p K)}
    {num : β → MvPolynomial α (WittVector p K)} {a : ℕ} (P R : Fin a → ExplicitBoundsCarrier_2 K n (α ⊕ β))
    (g : ExplicitBoundsCarrier_2 K n (α ⊕ β)) (h : ∀ j, InlDenCondition p K n den num (P j - g * R j)) :
    InlDenCondition p K n den num (∏ j, P j - g ^ a * ∏ j, R j) := by
  intro S _ _ x h0 hrel
  have hj : ∀ j ∈ Finset.univ, ev K _ x (P j) = ev K _ x g * ev K _ x (R j) := fun j _ => by
    simpa [sub_eq_zero] using h j S x h0 hrel
  rw [map_sub, map_mul, map_pow, map_prod, map_prod, Finset.prod_congr rfl hj,
    Finset.prod_mul_distrib, Fin.prod_const, sub_self]

theorem evalConditionDen_3 {α β : Type} {den : MvPolynomial α (WittVector p K)}
    {num : β → MvPolynomial α (WittVector p K)} {Y Z : ExplicitBoundsCarrier_2 K n (α ⊕ β)} (a : ℕ)
    (h : InlDenCondition p K n den num (Y - Z)) :
    InlDenCondition p K n den num (Y ^ a - Z ^ a) := by
  intro S _ _ x h0 hrel
  have := h S x h0 hrel
  rw [map_sub, sub_eq_zero] at this
  rw [map_sub, map_pow, map_pow, this, sub_self]

theorem pullInl {α β : Type} (u : α) :
    aevalIdentityInl_7 p K n (β := β) u = preimageImpl p K n Sum.inl (grpOverInr p K n u) := by
  rw [grpOverInr, map_pow, aevalIdentityIdentity_53]
  rfl

theorem denPull {α β : Type} (den : MvPolynomial α (WittVector p K)) :
    aevalIdentityInl_4 p K n (β := β) den =
      preimageImpl p K n Sum.inl ((mvPolynomialWittVector p K (aevalIdentity p (fun _ : α => n) K) den).coeff 0 ^
        p ^ (n - 1)) := by
  rw [map_pow, aevalIdentityInl_4]
  congr 1
  have hmapImpl : (WittVector.map (preimageImpl p K n (Sum.inl : α → α ⊕ β)).toRingHom).comp
      (mvPolynomialWittVector p K (aevalIdentity p (fun _ : α => n) K)) =
        mvPolynomialWittVector p K fun a => aevalIdentity p (fun _ : α ⊕ β => n) K (.inl a) := by
    rw [mvPolynomialWittVector, comp_eval₂Hom, mvPolynomialWittVector]
    congr 1
    · ext c j
      simp [WittVector.map_coeff]
    · funext a
      exact WittVector.ext fun j => (WittVector.map_coeff _ _ _).trans (aevalIdentityIdentity_53 a j)
  rw [← hmapImpl, RingHom.comp_apply, WittVector.map_coeff]
  rfl

variable [CharP K p]

theorem denSubmoduleDep {α β : Type} (hn : 0 < n) {den : MvPolynomial α (WittVector p K)}
    {N : ℕ} (hden : den.totalDegree ≤ N) :
    aevalIdentityInl_4 p K n (β := β) den ∈ submoduleDep p (fun _ : α ⊕ β => n) K 1 N := by
  have key : aevalIdentityInl_4 p K n (β := β) den = ((wittVector_19 p n (ExplicitBoundsCarrier_2 K n (α ⊕ β))).comp
      (mvPolynomialWittVector p K fun a => aevalIdentity p (fun _ : α ⊕ β => n) K (.inl a))) den := rfl
  rw [key, mvPolynomialWittVector, comp_eval₂Hom, coe_eval₂Hom, eval₂_eq]
  refine Submodule.sum_mem _ fun m hm => ?_
  have hc : ((wittVector_19 p n (ExplicitBoundsCarrier_2 K n (α ⊕ β))).comp
      (WittVector.map (algebraMap K (ExplicitBoundsCarrier_2 K n (α ⊕ β))))) (den.coeff m) =
        algebraMap K (ExplicitBoundsCarrier_2 K n (α ⊕ β)) ((den.coeff m).coeff 0 ^ p ^ (n - 1)) := by
    rw [RingHom.comp_apply, wittVectorEqCoeff_2, WittVector.map_coeff, map_pow]
  rw [hc, ← Algebra.smul_def]
  refine Submodule.smul_mem _ _ (qMemDep
    (ExplicitBounds.DepFactTheory.prodMemDep _ _ (fun i => (m i : ℝ) * 1)
      fun i _ => powMemDep (submoduleDepMembership_3 (K := K) hn (Sum.inl i : α ⊕ β)) _) ?_)
  have := (le_totalDegree hm).trans hden
  simp only [mul_one]
  exact_mod_cast this

end Helpers

theorem existsPrimeCharP_2 (n N : ℕ) (hn : 0 < n) : ∃ t : ℕ, ∀ k κ a : ℕ, ∃ E k' : ℕ,
    ∀ (p : ℕ) [Fact p.Prime] (K α β σ : Type) [Field K] [CharP K p] [Fintype α] [Fintype β]
      (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K))
      (e : σ → α) (u : α) (τ : α ⊕ β → ℝ) (γ t₀ : ℝ), den.totalDegree ≤ N →
      (∀ l, (num l).totalDegree ≤ N) → aevalIdentityInl_4 p K n (β := β) den ≠ 0 →
      (∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) → SizedFibreCondition p K n den num e u τ γ κ k →
      SubmoduleDenCondition p K n den num e u τ (a * γ + t₀ * t) a a κ E k' := by
  refine ⟨(n * N + N + 1) * 1, fun k κ a => ?_⟩
  obtain ⟨b, hb⟩ : ∃ b : ℕ, b = a * (N + κ + 2 * k + 1) + 1 := ⟨_, rfl⟩
  have hb1 : 1 ≤ b := by omega
  have hab : ∀ x : ℕ, x ≤ N + κ + 2 * k + 1 → a * x ≤ b := fun x hx =>
    hb ▸ (Nat.mul_le_mul_left a hx).trans (Nat.le_succ _)
  refine ⟨n * (b - 1) + (n + a), b + n * N * b + (a + n) * N + a * k + (n * N + N + 1) * 1, ?_⟩
  intro p _ K α β σ _ _ _ _ den num e u τ γ t₀ hden hnum hEqInProof_34 hτ hfam
  classical
  obtain ⟨m, P, R, A, h, hPR, listHeightLog, hhom, hY⟩ := hfam
  obtain ⟨hPull_12, -, -, hdiscInProof_3, -⟩ := denNumHjDep p K n
  obtain ⟨T, hCoefficientNormDen_2, coefficientNormInProof, hNatDegreeIdentity_2, hCoefficientNormDen⟩ := hPull_12 α β den num N 1 hn one_pos hden hnum hEqInProof_34
  set k' : ℕ := b + n * N * b + (a + n) * N + a * k + (n * N + N + 1) * 1 with hk'
  set D := aevalIdentityInl_4 p K n (β := β) den
  set H : ExplicitBoundsCarrier_2 K n (α ⊕ β) := grpOver p _ K (rename (fun s => Sum.inl (e s)) h)
  set submoduleInProof_41 : ExplicitBoundsCarrier_2 K n (α ⊕ β) := aevalIdentityInl_7 p K n (β := β) u with hxb
  have ht₀ : 0 ≤ t₀ := (hτ (.inl u)).1.trans (hτ (.inl u)).2
  have honeImpl : ∀ l : α ⊕ β, 0 ≤ (1 : α ⊕ β → ℝ) l ∧ (1 : α ⊕ β → ℝ) l ≤ 1 :=
    fun _ => ⟨zero_le_one, le_rfl⟩
  have hD : D ∈ submoduleDep p (fun _ : α ⊕ β => n) K 1 N := denSubmoduleDep hn hden
  have hH : H ∈ submoduleDep p (fun _ : α ⊕ β => n) K 1 κ := by
    have h1 := grpOverMemSubmoduleDep (p := p) (K := K) (dep := fun _ : α ⊕ β => n) (fun _ => hn)
      (hhom.rename_isHomogeneous (f := fun s => (Sum.inl (e s) : α ⊕ β)))
    exact depIffSupport.2 fun c hc => le_of_eq (depIffSupport_2.1 h1 c hc)
  have hSubmoduleEqInl : submoduleInProof_41 ∈ submoduleDep p (fun _ : α ⊕ β => n) K 1 1 := submoduleDepMembership_3 hn (Sum.inl u : α ⊕ β)
  have hpullImpl : ∀ (c : ℝ) (x : ExplicitBoundsCarrier_2 K n α), x ∈ submoduleDep p _ K 1 c →
      preimageImpl p K n Sum.inl x ∈ submoduleDep p (fun _ : α ⊕ β => n) K 1 c :=
    fun c x hx => (hdiscInProof_3 Sum.inl Sum.inl_injective).1 1 c x hx
  have ncardInProof_5 : ∀ x : ExplicitBoundsCarrier_2 K n (α ⊕ β), x ∈ submoduleDep p _ K 1 (a * k) → T x ∈ submoduleDep p _ K 1 k' := by
    refine fun x hx => qMemDep (hNatDegreeIdentity_2 1 1 _ x zero_le_one honeImpl hx) ?_
    have : ((a * k + (n * N + N + 1) * 1 : ℕ) : ℝ) ≤ k' := by exact_mod_cast (by omega : _ ≤ k')
    push_cast at this ⊢
    linarith
  have hRelIdentity_5 : ∀ c : ℕ, submoduleInProof_255 p K n ((1 : ℕ) : ℝ) c (aevalIdentityInl_5 p K n den num) =
      Arithmetic.submoduleInProof_15 p K n c (aevalIdentityInl_5 p K n den num) :=
    fun c => by simp only [submoduleInProof_255, Arithmetic.submoduleInProof_15, Nat.cast_one]
  let 𝒳 : Submodule K (ExplicitBoundsCarrier_2 K n (α ⊕ β)) :=
    Submodule.span K (Set.range fun f : Fin a → Fin m => T (∏ j, P (f j)))
  refine ⟨𝒳, ?_, ?_, ?_, h, listHeightLog, hhom, ?_⟩
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨f, rfl⟩
    exact ncardInProof_5 _ (prodMemSubmoduleDep _ fun j => (hPR (f j)).2.1)
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨f, rfl⟩
    exact hNatDegreeIdentity_2 τ t₀ _ _ ht₀ hτ (prodMemSubmoduleDep _ fun j => (hPR (f j)).1)
  ·
    have gen : ∀ f : Fin a → Fin m, ∃ B ∈ submoduleDep p (fun _ : α ⊕ β => n) K 1 k',
        D ^ (n * (b - 1) + (n + a)) * (T (∏ j, P (f j)) - submoduleInProof_41 ^ a * B) ∈
          Arithmetic.submoduleInProof_15 p K n k' (aevalIdentityInl_5 p K n den num) * submoduleDep p _ K 1 k' := by
      intro f
      refine ⟨T (∏ j, R (f j)), ncardInProof_5 _ (prodMemSubmoduleDep _ fun j => (hPR (f j)).2.2.1), ?_⟩
      have hvan := evalConditionDen_2 (den := den) (num := num) (fun j => P (f j))
        (fun j => R (f j)) submoduleInProof_41 fun j => (hPR (f j)).2.2.2.2
      have hdegImpl : ∏ j, P (f j) - submoduleInProof_41 ^ a * ∏ j, R (f j) ∈ submoduleDep p (fun _ : α ⊕ β => n) K 1 b := by
        refine sub_mem (qMemDep (prodMemSubmoduleDep _ fun j => (hPR (f j)).2.1) ?_)
          (qMemDep (mulMemDep (powMemDep hSubmoduleEqInl a)
            (prodMemSubmoduleDep _ fun j => (hPR (f j)).2.2.1)) ?_)
        · exact_mod_cast hab k (by omega)
        · have : ((a * (1 + k) : ℕ) : ℝ) ≤ b := by exact_mod_cast hab (1 + k) (by omega)
          push_cast at this ⊢
          linarith
      have hT := hCoefficientNormDen b _ hb1 hdegImpl hvan
      have sumCondition_5 : T (∏ j, P (f j) - submoduleInProof_41 ^ a * ∏ j, R (f j)) =
          T (∏ j, P (f j)) - submoduleInProof_41 ^ a * T (∏ j, R (f j)) := by
        rw [map_sub, hxb, pullInl, ← map_pow, hCoefficientNormDen_2]
      rw [hRelIdentity_5, sumCondition_5] at hT
      have hmul := mulMemDep_2 hT (powMemDep hD (n + a))
      rw [mul_right_comm (D ^ _), ← pow_add] at hmul
      refine submoduleBound_11 _ (by omega) ?_ hmul
      have : b + n * N * b + (a + n) * N ≤ k' := by omega
      have h2 : ((b + n * N * b + (a + n) * N : ℕ) : ℝ) ≤ k' := by exact_mod_cast this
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
      rw [mul_add, add_sub_add_comm, mul_add]
      exact add_mem h₁ h₂
    | smul c x _ hx =>
      obtain ⟨B, hB, h₁⟩ := hx
      refine ⟨c • B, Submodule.smul_mem _ c hB, ?_⟩
      rw [mul_smul_comm, ← smul_sub, mul_smul_comm]
      exact Submodule.smul_mem _ c h₁
  ·
    set Y : ExplicitBoundsCarrier_2 K n (α ⊕ β) := ∑ i, preimageImpl p K n Sum.inl (A i) * P i with hAlgebraMapEqAeval
    have hLamIdentity : Y ^ a =
        ∑ f : Fin a → Fin m, preimageImpl p K n Sum.inl (∏ j, A (f j)) * ∏ j, P (f j) := by
      rw [hAlgebraMapEqAeval, ← Fin.prod_const, Finset.prod_univ_sum (fun _ => Finset.univ)
        (fun _ i => preimageImpl p K n Sum.inl (A i) * P i), Fintype.piFinset_univ]
      exact Finset.sum_congr rfl fun f _ => by rw [Finset.prod_mul_distrib, map_prod]
    have hvan : InlDenCondition p K n den num ((D * H) ^ a - Y ^ a) := evalConditionDen_3 a hY
    have hSubgroupZModEqSubmodule : Y ∈ submoduleDep p (fun _ : α ⊕ β => n) K 1 (k + k) :=
      Submodule.sum_mem _ fun i _ => mulMemDep (hpullImpl _ _ (hPR i).2.2.2.1) (hPR i).2.1
    have hdegImpl : (D * H) ^ a - Y ^ a ∈ submoduleDep p (fun _ : α ⊕ β => n) K 1 b := by
      refine sub_mem (qMemDep (powMemDep (mulMemDep hD hH) a) ?_)
        (qMemDep (powMemDep hSubgroupZModEqSubmodule a) ?_)
      · exact_mod_cast hab (N + κ) (by omega)
      · exact_mod_cast hab (k + k) (by omega)
    have hT := hCoefficientNormDen b _ hb1 hdegImpl hvan
    rw [hRelIdentity_5] at hT
    have realInProof_52 : (D * H) ^ a = preimageImpl p K n Sum.inl
        (((mvPolynomialWittVector p K (aevalIdentity p (fun _ : α => n) K) den).coeff 0 ^ p ^ (n - 1) *
          grpOver p _ K (rename e h)) ^ a) := by
      rw [map_pow, map_mul, (hdiscInProof_3 Sum.inl Sum.inl_injective).2.2.2.1, rename_rename,
        ← denPull]
      rfl
    have hPowIdentity_47 : T ((D * H) ^ a) = (D * H) ^ a * D ^ (n * 1) := by
      conv_lhs => rw [← mul_one ((D * H) ^ a), realInProof_52, hCoefficientNormDen_2, coefficientNormInProof, ← realInProof_52]
    have hTY : T (Y ^ a) =
        ∑ f : Fin a → Fin m, preimageImpl p K n Sum.inl (∏ j, A (f j)) * T (∏ j, P (f j)) := by
      rw [hLamIdentity, map_sum]
      exact Finset.sum_congr rfl fun f _ => hCoefficientNormDen_2 _ _
    have heq : D ^ (n * (b - 1) + (n + a)) * H ^ a = D ^ (n * (b - 1)) * T ((D * H) ^ a - Y ^ a) +
        ∑ f : Fin a → Fin m,
          D ^ (n * (b - 1)) * (preimageImpl p K n Sum.inl (∏ j, A (f j)) * T (∏ j, P (f j))) := by
      rw [map_sub, hPowIdentity_47, hTY, mul_sub, Finset.mul_sum]
      ring
    rw [heq]
    refine add_mem ?_ (Submodule.sum_mem _ fun f _ => ?_)
    · refine (mul_le_mul' le_sup_right le_rfl :
        Arithmetic.submoduleInProof_15 p K n k' (aevalIdentityInl_5 p K n den num) * submoduleDep p _ K 1 k' ≤ (𝒳 ⊔ _) * _) ?_
      refine submoduleBound_11 _ (by omega) ?_ hT
      have : b + n * N * b ≤ k' := by omega
      exact_mod_cast this
    · rw [← mul_assoc, mul_comm (D ^ (n * (b - 1)) * _) (T _)]
      refine Submodule.mul_mem_mul (le_sup_left (a := 𝒳) (Submodule.subset_span ⟨f, rfl⟩)) ?_
      refine qMemDep (mulMemDep (powMemDep hD _)
        (hpullImpl _ _ (prodMemSubmoduleDep _ fun j => (hPR (f j)).2.2.2.1))) ?_
      have h1 : n * (b - 1) * N ≤ n * N * b := by
        rw [show n * (b - 1) * N = n * N * (b - 1) by ring]
        exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      have h3 : ((n * (b - 1) * N + a * k : ℕ) : ℝ) ≤ k' := by exact_mod_cast (by omega : _ ≤ k')
      push_cast at h3 ⊢
      linarith

end ExplicitBounds.AbcToolkit.AlgOfSizeQuotOfSizeCondition
