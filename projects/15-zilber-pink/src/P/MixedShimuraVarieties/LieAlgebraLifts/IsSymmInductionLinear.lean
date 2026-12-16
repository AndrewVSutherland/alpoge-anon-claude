import P.MixedShimuraVarieties.LieAlgebraLifts.TraceEndInlInjective

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.C
open Matrix Complex SiegelModularVarieties Filter Topology MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
variable {M : ℕ}
open Finsupp (degree mapDomain)

section
variable {κ : Type} (x : κ → ℂ)
def finsuppAntidiagIffDegree (β : κ →₀ ℕ) : ℂ := β.prod fun k e => x k ^ e
@[simp] theorem oneIdentity_286 : finsuppAntidiagIffDegree x 0 = 1 := rfl
@[simp] theorem addEqMul_7 (β β' : κ →₀ ℕ) : finsuppAntidiagIffDegree x (β + β') = finsuppAntidiagIffDegree x β * finsuppAntidiagIffDegree x β' :=
  Finsupp.prod_add_index' (fun _ => pow_zero _) fun _ _ _ => pow_add _ _ _
@[simp] theorem finsuppEqPow_2 (k : κ) (e : ℕ) : finsuppAntidiagIffDegree x (Finsupp.single k e) = x k ^ e := Finsupp.prod_single_index (pow_zero _)
theorem powIdentity_60 (n : ℕ) (β : κ →₀ ℕ) : finsuppAntidiagIffDegree x (n • β) = finsuppAntidiagIffDegree x β ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul, addEqMul_7, ih, pow_succ]
theorem sumEqProd_2 {ι : Type} (s : Finset ι) (f : ι → κ →₀ ℕ) : finsuppAntidiagIffDegree x (∑ i ∈ s, f i) = ∏ i ∈ s, finsuppAntidiagIffDegree x (f i) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s h ih => rw [Finset.sum_cons, Finset.prod_cons, addEqMul_7, ih]
theorem mulIdentity_147 (y : κ → ℂ) (β : κ →₀ ℕ) : finsuppAntidiagIffDegree (fun k => x k * y k) β = finsuppAntidiagIffDegree x β * finsuppAntidiagIffDegree y β := by
  simp only [finsuppAntidiagIffDegree, mul_pow, Finsupp.prod_mul]
theorem degreeIdentity_5 (s : ℂ) (β : κ →₀ ℕ) : finsuppAntidiagIffDegree (s • x) β = s ^ degree β * finsuppAntidiagIffDegree x β := by
  induction β using Finsupp.induction_linear with
  | zero => simp
  | add a b h h' => rw [addEqMul_7, addEqMul_7, h, h', map_add, pow_add]; ring
  | single k e => simp [mul_pow]
theorem mapDomainIdentity {κ' : Type} (f : κ' → κ) (β : κ' →₀ ℕ) : finsuppAntidiagIffDegree x (mapDomain f β) = finsuppAntidiagIffDegree (fun k => x (f k)) β :=
  Finsupp.prod_mapDomain_index (fun _ => pow_zero _) fun _ _ _ => pow_add _ _ _
theorem evalEqMul (β : κ →₀ ℕ) (a : ℂ) : eval x (monomial β a) = a * finsuppAntidiagIffDegree x β := eval_monomial
variable {x}
theorem supportIff_2 {β : κ →₀ ℕ} : finsuppAntidiagIffDegree x β ≠ 0 ↔ ∀ k ∈ β.support, x k ≠ 0 :=
  Finset.prod_ne_zero_iff.trans (forall₂_congr fun _ h => pow_ne_zero_iff (Finsupp.mem_support_iff.1 h))
theorem powNeZeroDegreeIdentity {ι : Type} {α : ι → κ →₀ ℕ} {N : ℕ} (h : ∀ i, degree (α i) = N) {y : κ → ℂ} (p : IdealIndRenameBindData x y) :
    IdealIndRenameBindData (optionEquivLeftEqZero α x) (optionEquivLeftEqZero α y) := by
  obtain ⟨s, s0, rfl⟩ := p
  exact ⟨s ^ N, pow_ne_zero _ s0, funext fun i => h i ▸ degreeIdentity_5 x s (α i)⟩
end

theorem existsSubmoduleSpan {O : Type} [Fintype O] (G : Set (O → ℚ)) (y : O → ℂ) (y0Impl : ∀ o, y o ≠ 0)
    (h : ∀ p q : O → ℕ, (∀ v ∈ G, ∑ o, (p o : ℚ) * v o = ∑ o, (q o : ℚ) * v o) → ∏ o, y o ^ p o = ∏ o, y o ^ q o) :
    ∃ w ∈ Submodule.span ℂ ((fun (v : O → ℚ) o => (v o : ℂ)) '' G), ∀ o, y o = ex (w o) := by
  choose w hw using fun o => (⟨_, logEqZ (y0Impl o)⟩ : ∃ w, ex w = y o)
  have e : ∀ (R : Type) [CommRing R] (a : O → ℤ) (v : O → R), ∑ o, (a o : R) * v o =
      ∑ o, ((a o).toNat : R) * v o - ∑ o, ((-a o).toNat : R) * v o := fun R _ a v => by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun o _ => by
      rw [← sub_mul, ← Int.cast_natCast, ← Int.cast_natCast (-a o).toNat, ← Int.cast_sub, Int.toNat_sub_toNat_neg]
  obtain ⟨n, hn⟩ := evalIdentity_3 G w fun a ha => by
    rw [e]
    refine expIdentity_7 ?_
    simp only [hasSumGtFactorial, mulEqPow_14, hw]
    exact h _ _ fun v hvImpl => sub_eq_zero.1 ((e ℚ a v).symm.trans (ha v hvImpl))
  exact ⟨_, hn, fun o => by rw [sub_eq_add_neg, addEqMul, ← Int.cast_neg, mulEqPow, mul_one, hw]⟩

def valuationLePow : (elimAddCases g r M →₀ ℕ) →+ (Ox r → ℕ) := Finsupp.liftAddHom fun k => AddMonoidHom.single (fun _ => ℕ) k.1
@[simp] theorem finsuppEqSingle_2 (k : elimAddCases g r M) (e : ℕ) : valuationLePow (Finsupp.single k e) = Pi.single k.1 e :=
  Finsupp.liftAddHom_apply_single _ _ _
def inrGtEqMatrix (c : Ox r → toLexInProof g M) : (Ox r → ℕ) →+ (elimAddCases g r M →₀ ℕ) :=
  ⟨⟨fun d => ∑ o, Finsupp.single (o, c o) (d o), by simp⟩, fun a b => by
    simp only [Pi.add_apply, Finsupp.single_add, Finset.sum_add_distrib]⟩
theorem finsuppIdentity_62 (c : Ox r → toLexInProof g M) (d : Ox r → ℕ) : inrGtEqMatrix c d = ∑ o, Finsupp.single (o, c o) (d o) := rfl
@[simp] theorem singleEqFinsupp (c : Ox r → toLexInProof g M) (o : Ox r) (e : ℕ) : inrGtEqMatrix c (Pi.single o e) = Finsupp.single (o, c o) e := by
  rw [finsuppIdentity_62, Finset.sum_eq_single o (fun b _ h => by simp [h]) (by simp), Pi.single_eq_same]
@[simp] theorem dIdentity_2 (c : Ox r → toLexInProof g M) (d : Ox r → ℕ) : valuationLePow (inrGtEqMatrix c d) = d := by
  simp only [finsuppIdentity_62, map_sum, finsuppEqSingle_2, Finset.univ_sum_single]
theorem prodIdentity_16 (x : elimAddCases g r M → ℂ) (c : Ox r → toLexInProof g M) (d : Ox r → ℕ) : finsuppAntidiagIffDegree x (inrGtEqMatrix c d) = ∏ o, x (o, c o) ^ d o := by
  simp only [finsuppIdentity_62, sumEqProd_2, finsuppEqPow_2]
def wt {R : Type} [CommRing R] (v : Ox r → R) : (elimAddCases g r M →₀ ℕ) →+ R :=
  ⟨⟨fun β => ∑ o, (valuationLePow β o : R) * v o, by simp⟩, fun a b => by
    simp only [map_add, Pi.add_apply, Nat.cast_add, add_mul, Finset.sum_add_distrib]⟩
theorem sumIdentity_96 {R : Type} [CommRing R] (v : Ox r → R) (β : elimAddCases g r M →₀ ℕ) : wt v β = ∑ o, (valuationLePow β o : R) * v o := rfl
@[simp] theorem finsuppIdentity_30 {R : Type} [CommRing R] (v : Ox r → R) (k : elimAddCases g r M) (e : ℕ) :
    wt v (Finsupp.single k e) = e * v k.1 := by
  rw [sumIdentity_96, finsuppEqSingle_2, Finset.sum_eq_single k.1 (fun b _ h => by simp [h]) (by simp), Pi.single_eq_same]
theorem inlIdentity_9 (v : Ox r → ℚ) (β : elimAddCases g r M →₀ ℕ) : (β.sum fun k e => (e : ℚ) * v k.1) = wt v β := by
  conv_rhs => rw [← β.sum_single, map_finsuppSum]
  simp only [finsuppIdentity_30]
theorem singleEqInr (β : elimAddCases g r M →₀ ℕ) : wt (1 : Ox r → ℚ) β = degree β := by
  rw [← inlIdentity_9]; simp [Finsupp.sum, Finsupp.degree_apply]
theorem finsuppInductionLinearGt (w : Ox r → ℂ) (β : elimAddCases g r M →₀ ℕ) : finsuppAntidiagIffDegree (fun k => ex (w k.1)) β = ex (wt w β) := by
  induction β using Finsupp.induction_linear with
  | zero => simp [oneIdentity]
  | add a b h h' => rw [addEqMul_7, h, h', map_add, addEqMul]
  | single k e => simp [mulEqPow_14]
def isAdicCompleteIdeal (S : subalgebraInProof_3 r ℚ) (o : Ox r) : ℚ := inlIdentity o ⬝ᵥ S *ᵥ inlIdentity o
def subgroupEquiv (𝔲 : Sub r) : Set (Ox r → ℚ) := insert 1 (isAdicCompleteIdeal '' 𝔲)
theorem elimIff_4 {𝔲 : Sub r} {β β' : elimAddCases g r M →₀ ℕ} : DegreeSumCondition 𝔲 β β' ↔ ∀ v ∈ subgroupEquiv 𝔲, wt v β = wt v β' := by
  rw [subgroupEquiv, Set.forall_mem_insert, Set.forall_mem_image, singleEqInr, singleEqInr, Nat.cast_inj]
  exact and_congr_right' (forall₂_congr fun S _ => by rw [← inlIdentity_9, ← inlIdentity_9]; rfl)
theorem elimIffSumIdentity {𝔲 : Sub r} {β β' : elimAddCases g r M →₀ ℕ} (h : valuationLePow β = valuationLePow β') : DegreeSumCondition 𝔲 β β' :=
  elimIff_4.2 fun v _ => by rw [sumIdentity_96, sumIdentity_96, h]
theorem addEqMul_4 (S S' : Pt r) (o : Ox r) : subMemSubmodule (S + S') o = subMemSubmodule S o + subMemSubmodule S' o := by
  rw [subMemSubmodule, subMemSubmodule, subMemSubmodule, add_mulVec, dotProduct_add, add_div]
theorem condIdentity_4 (a : ℂ) (S : Pt r) (o : Ox r) : subMemSubmodule (a • S) o = a * subMemSubmodule S o := by
  rw [subMemSubmodule, subMemSubmodule, smul_mulVec, dotProduct_smul, smul_eq_mul, mul_div_assoc]
theorem castIdentity_40 (S : subalgebraInProof_3 r ℚ) (o : Ox r) : subMemSubmodule (S.map Rat.cast) o = isAdicCompleteIdeal S o / 2 := by
  simp [subMemSubmodule, isAdicCompleteIdeal, dotProduct, mulVec]
theorem valueEqZero_1129 (S : Pt r) : subMemSubmodule S none = 0 := by simp [subMemSubmodule, inlIdentity, dotProduct]
theorem inlIdentityDotProductEq (S : Pt r) (i : Fin r) (h) : subMemSubmodule S (some ⟨(i, i), h⟩) = S i i / 2 := by
  simp [subMemSubmodule, inlIdentity, dotProduct, mulVec, apply_ite (Rat.cast : ℚ → ℂ)]
theorem addIdentity_882 (S : Pt r) {i j : Fin r} (n : i ≠ j) (h) :
    subMemSubmodule S (some ⟨(i, j), h⟩) = (S i i + S i j + S j i + S j j) / 2 := by
  rw [subMemSubmodule, show (fun k => (inlIdentity (some ⟨(i, j), h⟩) k : ℂ)) = Pi.single i 1 + Pi.single j 1 from funext fun k => by
    by_cases a : k = i
    · simp [inlIdentity, a, n]
    · by_cases b : k = j <;> simp [inlIdentity, a, b, n.symm]]
  simp [mulVec_add]
  ring
theorem isSymmEqAdd (w : Ox r → ℂ) : ∃ S : Pt r, S.IsSymm ∧ ∀ o, w o = w none + subMemSubmodule S o := by
  let u : Fin r → Fin r → ℂ := fun i j => w (some ⟨(min i j, max i j), min_le_max⟩) - w none
  have subIsSymm : ∀ i j, u j i = u i j := fun i j => by simp only [u, min_comm j, max_comm j]
  refine ⟨Matrix.of fun i j => if i = j then 2 * u i i else u i j - u i i - u j j, ?_, ?_⟩
  · ext i j
    by_cases h : i = j
    · simp [h]
    · simp only [transpose_apply, of_apply, h, Ne.symm h, if_false, subIsSymm i j]; ring
  · rintro (_ | ⟨⟨i, j⟩, h⟩)
    · rw [valueEqZero_1129, add_zero]
    have : u i j = w (some ⟨(i, j), h⟩) - w none := by
      have h' : i ≤ j := h
      simp only [u, min_eq_left h', max_eq_right h']
    by_cases n : i = j
    · subst n; rw [inlIdentityDotProductEq, of_apply, if_pos rfl, this]; ring
    · rw [addIdentity_882 _ n]
      simp only [of_apply, n, Ne.symm n, if_false, if_true, subIsSymm i j, this]; ring
theorem injectiveInProof_34 {S : subalgebraInProof_3 r ℚ} (h : S.IsSymm) (e : isAdicCompleteIdeal S = 0) : S = 0 := by
  have z : ∀ o, subMemSubmodule (S.map Rat.cast) o = 0 := fun o => by simp [castIdentity_40, e]
  have d : ∀ i, S i i = 0 := fun i => by simpa [inlIdentityDotProductEq] using z (some ⟨(i, i), le_rfl⟩)
  have o : ∀ i j, i < j → S i j = 0 := fun i j a => by
    simpa [addIdentity_882 _ a.ne, d, h.apply i j] using z (some ⟨(i, j), a.le⟩)
  ext i j
  rcases lt_trichotomy i j with a | rfl | a
  exacts [o i j a, d i, (h.apply j i).trans (o j i a)]
def powBoundInProof_16 (β : elimAddCases g r M →₀ ℕ) : Pt r →ₗ[ℂ] ℂ where
  toFun S := wt (subMemSubmodule S) β
  map_add' S S' := by simp only [sumIdentity_96, addEqMul_4, mul_add, Finset.sum_add_distrib]
  map_smul' a S := by simp only [sumIdentity_96, condIdentity_4, Finset.mul_sum, mul_left_comm, smul_eq_mul, RingHom.id_apply]
theorem powBoundIdentity_4 (β : elimAddCases g r M →₀ ℕ) (S : subalgebraInProof_3 r ℚ) : powBoundInProof_16 β (S.map Rat.cast) = (wt (isAdicCompleteIdeal S) β / 2 : ℚ) := by
  change wt _ _ = _
  simp only [sumIdentity_96, castIdentity_40, Finset.sum_div, mul_div_assoc]
  push_cast; rfl
theorem powBoundIdentity_2 {𝔲 : Sub r} {β β' : elimAddCases g r M →₀ ℕ} (h : DegreeSumCondition 𝔲 β β') {S : Pt r} (m : S ∈ submoduleMatrix_6 ℂ 𝔲) : powBoundInProof_16 β S = powBoundInProof_16 β' S :=
  LinearMap.eqOn_span (by rintro _ ⟨A, a, rfl⟩; rw [powBoundIdentity_4, powBoundIdentity_4, elimIff_4.1 h _ (.inr ⟨A, a, rfl⟩)]) m
theorem submoduleMatrixEqAdd {𝔲 : Sub r} {w : Ox r → ℂ} (h : w ∈ Submodule.span ℂ ((fun (v : Ox r → ℚ) o => (v o : ℂ)) '' subgroupEquiv 𝔲)) :
    ∃ a, ∃ S ∈ submoduleMatrix_6 ℂ 𝔲, ∀ o, w o = a + subMemSubmodule S o := by
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨_, rfl | ⟨A, a, rfl⟩, rfl⟩ := hx
    · exact ⟨1, 0, zero_mem _, fun o => by simp [subMemSubmodule]⟩
    · exact ⟨0, (2 : ℂ) • A.map Rat.cast, Submodule.smul_mem _ _ (Submodule.subset_span ⟨A, a, rfl⟩), fun o => by
        rw [condIdentity_4, castIdentity_40]; ring⟩
  | zero => exact ⟨0, 0, zero_mem _, fun o => by simp [subMemSubmodule]⟩
  | add x y _ _ a b =>
    obtain ⟨a, S, m, e⟩ := a
    obtain ⟨a', S', m', e'⟩ := b
    exact ⟨a + a', _, add_mem m m', fun o => by rw [Pi.add_apply, e, e', addEqMul_4]; ring⟩
  | smul t x _ a =>
    obtain ⟨a, S, m, e⟩ := a
    exact ⟨t * a, _, Submodule.smul_mem _ t m, fun o => by rw [Pi.smul_apply, e, condIdentity_4, smul_eq_mul]; ring⟩
theorem distBoundEqPowBound (l : submoduleFrame) (b1Impl : B1Impl) {T : Pt (g + r)} (h : T ∈ detEqUniv g r) {S : Pt r} (hS : S.IsSymm)
    (β : elimAddCases g r M →₀ ℕ) : finsuppAntidiagIffDegree (co M (T + distBound_6 g S)) β = ex (powBoundInProof_16 β S) * finsuppAntidiagIffDegree (co M T) β := by
  rw [funext ((distBoundEqMul_2 l b1Impl h hS).2 M), mulIdentity_147, finsuppInductionLinearGt (subMemSubmodule S)]; rfl
theorem submoduleSubmoduleEqSubmodule (l : submoduleFrame) {𝔲 : Sub r} (h : ∀ S ∈ 𝔲, S.IsSymm) {T : Pt (g + r)} (hT : T ∈ detEqUniv g r) :
    submoduleSubmodule (detNeAlgebraMap g 𝔲) T = {T' | ∃ S ∈ submoduleMatrix_6 ℂ 𝔲, T' = T + distBound_6 g S} := (((l.extInProof_3 g r).2.2 T hT).2.2.2.2.2 𝔲 h).2.2.2
theorem aevalIdentity_36 {𝔲 : Sub r} {x : elimAddCases g r M → ℂ} {n : ℕ} {α : Fin n → elimAddCases g r M →₀ ℕ}
    (h : ∀ s : Finset (elimAddCases g r M →₀ ℕ), (∀ β ∈ s, ∀ β' ∈ s, DegreeSumCondition 𝔲 β β') → ∃ (γ : elimAddCases g r M →₀ ℕ) (e : ℕ),
      (∀ k ∈ γ.support, x k ≠ 0) ∧ ∀ β ∈ s, ∃ j : Fin e → Fin n, β + γ = ∑ i, α (j i)) {β β' : elimAddCases g r M →₀ ℕ}
    (k : DegreeSumCondition 𝔲 β β') : ∃ (γ : elimAddCases g r M →₀ ℕ) (e : ℕ) (j j' : Fin e → Fin n), finsuppAntidiagIffDegree x γ ≠ 0 ∧ ∀ y,
      finsuppAntidiagIffDegree y β * finsuppAntidiagIffDegree y γ = ∏ i, optionEquivLeftEqZero α y (j i) ∧ finsuppAntidiagIffDegree y β' * finsuppAntidiagIffDegree y γ = ∏ i, optionEquivLeftEqZero α y (j' i) := by
  classical
  obtain ⟨γ, e, a, b⟩ := h {β, β'} (by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro _ (rfl | rfl) _ (rfl | rfl)
    exacts [elimIffSumIdentity rfl, k, elimIff_4.2 fun v h => (elimIff_4.1 k v h).symm, elimIffSumIdentity rfl])
  obtain ⟨j, hj⟩ := b β (by simp)
  obtain ⟨j', hj'⟩ := b β' (by simp)
  exact ⟨γ, e, j, j', supportIff_2.2 a, fun y => ⟨by rw [← addEqMul_7, hj, sumEqProd_2]; rfl, by rw [← addEqMul_7, hj', sumEqProd_2]; rfl⟩⟩

end OptimalSubvarieties.C
