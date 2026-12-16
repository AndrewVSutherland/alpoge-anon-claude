module
public import P.EffectiveVojtaInequality.DegreeOneTransfer.Specialize

@[expose] public section

noncomputable section
namespace Arithmetic.V.DegreeOneTransfer
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic.WittVectorMethod.RationalPointInProof

namespace MemMulMemMulInductionOnTheory
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ}

theorem qMemDep {ι : Type} {ω : ι → ℝ} {x y : ℝ} {A : MatrixCoeffCarrier K n ι} (h : A ∈ submoduleDep p _ K ω x) (hxy : x ≤ y) :
    A ∈ submoduleDep p _ K ω y := depIffSupport.2 fun a ha => (depIffSupport.1 h a ha).trans hxy

theorem prodMemDep {ι α : Type} {ω : ι → ℝ} (s : Finset α) (A : α → MatrixCoeffCarrier K n ι) (d : α → ℝ)
    (h : ∀ i ∈ s, A i ∈ submoduleDep p _ K ω (d i)) : ∏ i ∈ s, A i ∈ submoduleDep p _ K ω (∑ i ∈ s, d i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using powMemDep (Submodule.zero_mem (submoduleDep p (fun _ : ι => n) K ω 0)) 0
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact mulMemDep (h a (Finset.mem_insert_self _ _)) (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

theorem prodMemSubmoduleDep {ι : Type} {ω : ι → ℝ} {a : ℕ} {γ : ℝ} (A : Fin a → MatrixCoeffCarrier K n ι)
    (h : ∀ j, A j ∈ submoduleDep p _ K ω γ) : ∏ j, A j ∈ submoduleDep p _ K ω (a * γ) := by
  have := prodMemDep Finset.univ A (fun _ => γ) fun j _ => h j
  rwa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this

theorem mulMemDep_2 {ι : Type} {M : Submodule K (MatrixCoeffCarrier K n ι)} {c c' : ℝ} {x y : MatrixCoeffCarrier K n ι}
    (hx : x ∈ M * submoduleDep p _ K 1 c) (hy : y ∈ submoduleDep p _ K 1 c') : x * y ∈ M * submoduleDep p _ K 1 (c + c') := by
  induction hx using Submodule.mul_induction_on' with
  | mem_mul_mem m hm d hd =>
    rw [mul_assoc]
    exact Submodule.mul_mem_mul hm (mulMemDep hd hy)
  | add x _ z _ hx hz =>
    rw [add_mul]
    exact add_mem hx hz

theorem submoduleBound_11 {ι κ : Type} (r : Pt p κ (MatrixCoeffCarrier K n ι)) {b k : ℕ} {c c' : ℝ} (hb : b ≤ k) (hc : c ≤ c') :
    submoduleInProof_15 p K n b r * submoduleDep p _ K 1 c ≤ submoduleInProof_15 p K n k r * submoduleDep p _ K 1 c' :=
  mul_le_mul' (Submodule.map_mono (inf_le_inf_left _ fun _ h => qMemDep h (by exact_mod_cast hb)))
    fun _ h => qMemDep h hc

def isOfFinOrderEqValuationIdentity {ι : Type} (l : ι) (j : ℕ) (h : j < n) : elimInr fun _ : ι => n := ⟨(l, j), h⟩

def grpOverInr (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) {ι : Type} (l : ι) : MatrixCoeffCarrier K n ι :=
  (aevalIdentity p (fun _ : ι => n) K l).coeff 0 ^ p ^ (n - 1)

def wittVector_63 (p : ℕ) [Fact p.Prime] (n : ℕ) (S : Type) [CommRing S] [CharP S p] : WittVector p S →+* S :=
  (iterateFrobenius S p (n - 1)).comp WittVector.constantCoeff

theorem wittVectorEqCoeff_22 {S : Type} [CommRing S] [CharP S p] (y : WittVector p S) :
    wittVector_63 p n S y = y.coeff 0 ^ p ^ (n - 1) := rfl

theorem submoduleDepMembership_3 {ι : Type} (hn : 0 < n) (l : ι) : grpOverInr p K n l ∈ submoduleDep p _ K 1 1 := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hu : (aevalIdentity p (fun _ : ι => n) K l).coeff 0 = (X (isOfFinOrderEqValuationIdentity l 0 hn) : MatrixCoeffCarrier K n ι) := dif_pos hn
  rw [grpOverInr, hu, X_pow_eq_monomial]
  refine depIffSupport.2 fun a ha => ?_
  rw [Finset.mem_singleton.1 (support_monomial_subset ha), asIdealEqP, Finsupp.weight_apply, Finsupp.sum_single_index (by simp)]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  simp only [natDegreeBound, isOfFinOrderEqValuationIdentity, Pi.one_apply, nsmul_eq_mul, Nat.succ_sub_one]
  push_cast
  rw [pow_succ (p : ℝ) m]
  field_simp
  simp

omit [Fact p.Prime] in
theorem aevalIdentityIdentity_53 {α β : Type} (a : α) (j : ℕ) :
    pull p K n (Sum.inl : α → α ⊕ β) ((aevalIdentity p (fun _ : α => n) K a).coeff j) =
      (aevalIdentity p (fun _ : α ⊕ β => n) K (.inl a)).coeff j := by
  by_cases h : j < n
  · have e : (aevalIdentity p (fun _ : α => n) K a).coeff j = X (isOfFinOrderEqValuationIdentity a j h) := dif_pos h
    rw [e, pull, ev, aeval_X]
    rfl
  · have e : (aevalIdentity p (fun _ : α => n) K a).coeff j = 0 := dif_neg h
    have e' : (aevalIdentity p (fun _ : α ⊕ β => n) K (.inl a)).coeff j = 0 := dif_neg h
    rw [e, e', map_zero]

theorem evalConditionDen_2 {α β : Type} {den : MvPolynomial α (WittVector p K)} {num : β → MvPolynomial α (WittVector p K)}
    {a : ℕ} (P R : Fin a → MatrixCoeffCarrier K n (α ⊕ β)) (g : MatrixCoeffCarrier K n (α ⊕ β))
    (h : ∀ j, EvalCondition p K n den num (P j - g * R j)) :
    EvalCondition p K n den num (∏ j, P j - g ^ a * ∏ j, R j) := by
  intro S _ _ x h0 hrel
  have hj : ∀ j ∈ Finset.univ, ev K _ x (P j) = ev K _ x g * ev K _ x (R j) := fun j _ => by
    have := h j S x h0 hrel
    rwa [map_sub, map_mul, sub_eq_zero] at this
  rw [map_sub, map_mul, map_pow, map_prod, map_prod, Finset.prod_congr rfl hj, Finset.prod_mul_distrib, Fin.prod_const,
    sub_self]

theorem evalConditionDen_3 {α β : Type} {den : MvPolynomial α (WittVector p K)} {num : β → MvPolynomial α (WittVector p K)}
    {Y Z : MatrixCoeffCarrier K n (α ⊕ β)} (a : ℕ) (h : EvalCondition p K n den num (Y - Z)) :
    EvalCondition p K n den num (Y ^ a - Z ^ a) := by
  intro S _ _ x h0 hrel
  have := h S x h0 hrel
  rw [map_sub, sub_eq_zero] at this
  rw [map_sub, map_pow, map_pow, this, sub_self]

theorem pullInl {α β : Type} (u : α) :
    aevalIdentityInl_2 p K n (β := β) u = pull p K n Sum.inl (grpOverInr p K n u) := by
  rw [grpOverInr, map_pow, aevalIdentityIdentity_53]
  rfl

theorem denPull {α β : Type} (den : MvPolynomial α (WittVector p K)) :
    aevalIdentityInl p K n (β := β) den =
      pull p K n Sum.inl ((mvPolynomialWittVector p K (aevalIdentity p (fun _ : α => n) K) den).coeff 0 ^ p ^ (n - 1)) := by
  rw [map_pow, aevalIdentityInl]
  congr 1
  have hmapImpl : (WittVector.map (pull p K n (Sum.inl : α → α ⊕ β)).toRingHom).comp
      (mvPolynomialWittVector p K (aevalIdentity p (fun _ : α => n) K)) = mvPolynomialWittVector p K fun a => aevalIdentity p (fun _ : α ⊕ β => n) K (.inl a) := by
    rw [mvPolynomialWittVector, comp_eval₂Hom, mvPolynomialWittVector]
    congr 1
    · ext c j
      simp [WittVector.map_coeff]
    · funext a
      refine WittVector.ext fun j => ?_
      rw [WittVector.map_coeff]
      exact aevalIdentityIdentity_53 a j
  rw [← hmapImpl, RingHom.comp_apply, WittVector.map_coeff]
  rfl

variable [CharP K p]

theorem denSubmoduleDep {α β : Type} (hn : 0 < n) {den : MvPolynomial α (WittVector p K)} {N : ℕ}
    (hden : den.totalDegree ≤ N) : aevalIdentityInl p K n (β := β) den ∈ submoduleDep p (fun _ : α ⊕ β => n) K 1 N := by
  have key : aevalIdentityInl p K n (β := β) den =
      ((wittVector_63 p n (MatrixCoeffCarrier K n (α ⊕ β))).comp (mvPolynomialWittVector p K fun a => aevalIdentity p (fun _ : α ⊕ β => n) K (.inl a))) den := rfl
  rw [key, mvPolynomialWittVector, comp_eval₂Hom, coe_eval₂Hom, eval₂_eq]
  refine Submodule.sum_mem _ fun m hm => ?_
  have hc : ((wittVector_63 p n (MatrixCoeffCarrier K n (α ⊕ β))).comp (WittVector.map (algebraMap K (MatrixCoeffCarrier K n (α ⊕ β))))) (den.coeff m) =
      algebraMap K (MatrixCoeffCarrier K n (α ⊕ β)) ((den.coeff m).coeff 0 ^ p ^ (n - 1)) := by
    rw [RingHom.comp_apply, wittVectorEqCoeff_22, WittVector.map_coeff, map_pow]
  rw [hc, ← Algebra.smul_def]
  refine Submodule.smul_mem _ _ (qMemDep (prodMemDep _ _ (fun i => (m i : ℝ) * 1)
    fun i _ => powMemDep (submoduleDepMembership_3 (K := K) hn (Sum.inl i : α ⊕ β)) _) ?_)
  have := (le_totalDegree hm).trans hden
  simp only [mul_one]
  exact_mod_cast this

end MemMulMemMulInductionOnTheory

open MemMulMemMulInductionOnTheory in
theorem mulLeMulLeftLeSucc : BirationalDataCondition_7 := by
  intro hGGIndepHspanHsize n N hn
  refine ⟨(n * N + N + 1) * 1, fun k κ a => ?_⟩
  obtain ⟨b, hb⟩ : ∃ b : ℕ, b = a * (N + κ + 2 * k + 1) + 1 := ⟨_, rfl⟩
  have hb1 : 1 ≤ b := by omega
  have hab : ∀ x : ℕ, x ≤ N + κ + 2 * k + 1 → a * x ≤ b := fun x hx =>
    hb ▸ (Nat.mul_le_mul_left a hx).trans (Nat.le_succ _)
  refine ⟨n * (b - 1) + n + a, b + n * N * b + (a + n) * N + a * k + (n * N + N + 1) * 1, ?_⟩
  intro p _ K α β σ _ _ _ _ den num e u τ γ t₀ hden hnum hEqInProof_34 hτ hfam
  classical
  obtain ⟨m, P, R, A, h, hPR, listHeightLog, hhom, hY⟩ := hfam
  obtain ⟨hPull_12, -, -, hdiscInProof_3, -⟩ := hGGIndepHspanHsize p K n
  obtain ⟨T, hCoefficientNormDen_2, coefficientNormInProof, hNatDegreeIdentity_2, hCoefficientNormDen⟩ := hPull_12 α β den num N 1 hn one_pos hden hnum hEqInProof_34
  set k' : ℕ := b + n * N * b + (a + n) * N + a * k + (n * N + N + 1) * 1 with hk'
  set D := aevalIdentityInl p K n (β := β) den with denInProof_12
  set H : MatrixCoeffCarrier K n (α ⊕ β) := grpOver p _ K (rename (fun s => Sum.inl (e s)) h) with hPInProof_3
  set submoduleInProof_41 : MatrixCoeffCarrier K n (α ⊕ β) := aevalIdentityInl_2 p K n (β := β) u with hxb
  have ht₀ : 0 ≤ t₀ := (hτ (.inl u)).1.trans (hτ (.inl u)).2
  have honeImpl : ∀ l : α ⊕ β, 0 ≤ (1 : α ⊕ β → ℝ) l ∧ (1 : α ⊕ β → ℝ) l ≤ 1 := fun _ => ⟨zero_le_one, le_rfl⟩
  have hD : D ∈ submoduleDep p (fun _ : α ⊕ β => n) K 1 N := denSubmoduleDep hn hden
  have hH : H ∈ submoduleDep p (fun _ : α ⊕ β => n) K 1 κ := by
    have h1 := grpOverMemSubmoduleDep (p := p) (K := K) (dep := fun _ : α ⊕ β => n) (fun _ => hn) (hhom.rename_isHomogeneous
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
  let 𝒳 : Submodule K (MatrixCoeffCarrier K n (α ⊕ β)) := Submodule.span K (Set.range fun f : Fin a → Fin m => T (∏ j, P (f j)))
  have hgen : ∀ f : Fin a → Fin m, T (∏ j, P (f j)) ∈ 𝒳 := fun f => Submodule.subset_span ⟨f, rfl⟩
  have hRelIdentity_5 : ∀ c : ℕ, maximalIdealIdentity p K n ((1 : ℕ) : ℝ) c (rel p K n den num) = submoduleInProof_15 p K n c (rel p K n den num) :=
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
      have hvan := evalConditionDen_2 (den := den) (num := num) (fun j => P (f j)) (fun j => R (f j)) submoduleInProof_41
        fun j => (hPR (f j)).2.2.2.2
      have hdegImpl : ∏ j, P (f j) - submoduleInProof_41 ^ a * ∏ j, R (f j) ∈ submoduleDep p (fun _ : α ⊕ β => n) K 1 b := by
        refine sub_mem (qMemDep (prodMemSubmoduleDep _ fun j => (hPR (f j)).2.1) ?_)
          (qMemDep (mulMemDep (powMemDep hSubmoduleEqInl a) (prodMemSubmoduleDep _ fun j => (hPR (f j)).2.2.1)) ?_)
        · exact_mod_cast hab k (by omega)
        · have := hab (1 + k) (by omega)
          have h' : ((a * (1 + k) : ℕ) : ℝ) ≤ (b : ℝ) := by exact_mod_cast this
          push_cast at h' ⊢
          linarith [h']
      have hT := hCoefficientNormDen b _ hb1 hdegImpl hvan
      rw [hRelIdentity_5] at hT
      have sumCondition_5 : T (∏ j, P (f j) - submoduleInProof_41 ^ a * ∏ j, R (f j)) = T (∏ j, P (f j)) - submoduleInProof_41 ^ a * T (∏ j, R (f j)) := by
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
          D ^ (n * (b - 1) + n + a) * (x - submoduleInProof_41 ^ a * B₁) + D ^ (n * (b - 1) + n + a) * (y - submoduleInProof_41 ^ a * B₂) := by ring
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
      Submodule.sum_mem _ fun i _ => mulMemDep ((hdiscInProof_3 Sum.inl Sum.inl_injective).1 1 _ _ (hPR i).2.2.2.1) (hPR i).2.1
    have hdegImpl : (D * H) ^ a - Y ^ a ∈ submoduleDep p (fun _ : α ⊕ β => n) K 1 b := by
      refine sub_mem (qMemDep (powMemDep (mulMemDep hD hH) a) ?_) (qMemDep (powMemDep hSubgroupZModEqSubmodule a) ?_)
      · exact_mod_cast hab (N + κ) (by omega)
      · exact_mod_cast hab (k + k) (by omega)
    have hT := hCoefficientNormDen b _ hb1 hdegImpl hvan
    rw [hRelIdentity_5] at hT
    have realInProof_52 : (D * H) ^ a = pull p K n Sum.inl
        (((mvPolynomialWittVector p K (aevalIdentity p (fun _ : α => n) K) den).coeff 0 ^ p ^ (n - 1) * grpOver p _ K (rename e h)) ^ a) := by
      rw [map_pow, map_mul, (hdiscInProof_3 Sum.inl Sum.inl_injective).2.2.2.1, rename_rename, ← denPull]
      rfl
    have hPowIdentity_47 : T ((D * H) ^ a) = (D * H) ^ a * D ^ (n * 1) := by
      conv_lhs => rw [← mul_one ((D * H) ^ a), realInProof_52, hCoefficientNormDen_2, coefficientNormInProof, ← realInProof_52]
    have hTY : T (Y ^ a) = ∑ f : Fin a → Fin m, pull p K n Sum.inl (∏ j, A (f j)) * T (∏ j, P (f j)) := by
      rw [hLamIdentity, map_sum]
      exact Finset.sum_congr rfl fun f _ => hCoefficientNormDen_2 _ _
    have heq : D ^ (n * (b - 1) + n + a) * H ^ a =
        D ^ (n * (b - 1)) * T ((D * H) ^ a - Y ^ a) +
          ∑ f : Fin a → Fin m, T (∏ j, P (f j)) * (D ^ (n * (b - 1)) * pull p K n Sum.inl (∏ j, A (f j))) := by
      rw [map_sub, hPowIdentity_47, hTY, mul_sub, Finset.mul_sum]
      have : ∑ f : Fin a → Fin m, D ^ (n * (b - 1)) * (pull p K n Sum.inl (∏ j, A (f j)) * T (∏ j, P (f j))) =
          ∑ f : Fin a → Fin m, T (∏ j, P (f j)) * (D ^ (n * (b - 1)) * pull p K n Sum.inl (∏ j, A (f j))) :=
        Finset.sum_congr rfl fun f _ => by ring
      rw [this]
      ring
    rw [heq]
    refine add_mem ?_ (Submodule.sum_mem _ fun f _ => ?_)
    · refine (mul_le_mul' le_sup_right le_rfl :
        submoduleInProof_15 p K n k' (rel p K n den num) * submoduleDep p _ K 1 k' ≤ (𝒳 ⊔ submoduleInProof_15 p K n k' (rel p K n den num)) * _) ?_
      refine submoduleBound_11 _ (by rw [hk']; omega) ?_ hT
      have h1 : b + n * N * b ≤ k' := by rw [hk']; omega
      exact_mod_cast h1
    · refine Submodule.mul_mem_mul (le_sup_left (a := 𝒳) (hgen f)) ?_
      refine qMemDep (mulMemDep (powMemDep hD _) (hXMemSubmoduleDep _ (prodMemSubmoduleDep _ fun j => (hPR (f j)).2.2.2.1))) ?_
      have h1 : n * (b - 1) * N ≤ n * N * b := by
        rw [show n * (b - 1) * N = n * N * (b - 1) by ring]
        exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      have h3 : n * (b - 1) * N + a * k ≤ k' := by rw [hk']; omega
      have h2 := (Nat.cast_le (α := ℝ)).2 h3
      push_cast at h2 ⊢
      linarith

end Arithmetic.V.DegreeOneTransfer
