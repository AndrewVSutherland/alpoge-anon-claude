import P.TranscendenceValuations.AckermannDegreeBounds.IsHomogeneousQuotient
import P.TranscendenceValuations.DescentWindows.RatFuncExistsConst
import P.TranscendenceValuations.DescentWindows.DifferentiableOnGtEval
import P.TranscendenceValuations.DescentDegreeBounds.DPosBind
import P.TranscendenceValuations.AckermannDegreeBounds.DPosPull
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SmallPointsDescent.OfNatLeCastLeOfAddLeAddRightTheory
open MvPolynomial Sum EffectiveElimination EffectiveElimination.C EffectiveElimination.C.SumAlgEquivSumAssocTheory Arithmetic.V.EffectiveForm Arithmetic.PolynomialElimination
open FunctionFieldHeights (AlgebraicClosureCarrier)
open ValuationHeightToolkit (affineHeightImpl affineHeightIdentity affineHeightIdentity_4 affineHeightEqZero affineHeightNonneg)
open Fintype (card)
attribute [local irreducible] EffectiveElimination.iteratedTower
noncomputable section
variable {γ ι α β σ : Type} [Fintype γ] [Fintype ι] [Fintype α] [Fintype β] [Fintype σ] {g d δ t n : ℕ} {H : ℝ}
theorem ackMembership {P : SubringMvPolynomialCarrier (Option γ)} {c : γ → AlgebraicClosureCarrier} (l : card γ ≤ g) (derivationSubmodule : EqvAddSubmonoidCondition g P) (H1 : 1 ≤ H) (hc : ∀ j, affineHeightImpl ![1, c j] ≤ H) {a : AlgebraicClosureCarrier}
    (h : P AlgebraicClosureCarrier fun o => o.elim a c) : ∃ b, affineHeightImpl ![1, b] ≤ (T 6 g : ℕ) * H ∧ P AlgebraicClosureCarrier fun o => o.elim b c := by
  by_cases al : ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra AlgebraicClosureCarrier Ω] (a : Ω),
    P Ω (fun o => o.elim a fun j => algebraMap AlgebraicClosureCarrier Ω (c j)) → IsAlgebraic AlgebraicClosureCarrier a
  · obtain ⟨S, -, s1, s2⟩ := topEqAlg γ g P c H l derivationSubmodule H1 hc al
    exact ⟨a, s1 _ (s2 _ h), h⟩
  simp only [not_forall] at al
  obtain ⟨Ω, _, _, _, b, p, tr⟩ := al
  obtain ⟨μ, m1, prodEqMul, maxLeMaxRightMap⟩ := gen derivationSubmodule c tr
  obtain ⟨m, modelInProof⟩ := SubmoduleMatrixCondition.polynomialNeZero_5 (L := AlgebraicClosureCarrier) prodEqMul (SubmoduleMatrixCondition.natDegreeLeTotalDegree_4.trans m1.1)
  have u : arithmeticInProof_13 g g + 1 ≤ T 6 g := cMFieldProperties 5 0 ((monoLeSucc (Le.subInProof_2 (j := 0) ((Nat.add_le_add_left (by omega) g).trans
    (xBound 0 _)))).add Le.ackBound)
  exact ⟨_, (affineHeightLeAdd_2 m).trans (le_trans (by exact_mod_cast (Nat.succ_le_of_lt m.2).trans u)
    (le_mul_of_one_le_right (Nat.cast_nonneg _) H1)), (maxLeMaxRightMap AlgebraicClosureCarrier _ modelInProof).2 p⟩
theorem elimLeMul_2 {P : SubringMvPolynomialCarrier (γ ⊕ ι)} {c : γ → AlgebraicClosureCarrier} (l : card γ + card ι ≤ g) (derivationSubmodule : EqvAddSubmonoidCondition g P) (H1 : 1 ≤ H) (hc : ∀ j, affineHeightImpl ![1, c j] ≤ H)
    {x : ι → AlgebraicClosureCarrier} (pxImpl : P AlgebraicClosureCarrier (Sum.elim c x)) : ∃ y, P AlgebraicClosureCarrier (Sum.elim c y) ∧ ∀ i, affineHeightImpl ![1, y i] ≤ (T 10 g : ℕ) * H := by
  classical
  have H0 := zero_le_one.trans H1
  have b : T 6 (g + g) ^ g ≤ T 10 g := cMFieldProperties 10 0 ((((Le.subInProof_2 (j := 0) (xBound_2 0 g)).add (.subInProof_2 (xBound_2 0 g))).T 6).pow (.subInProof_2 (xBound_2 0 g)))
  have b1Impl : 1 ≤ T 6 (g + g) := le_trans (by norm_num) (containsSpecialLinear 6 _)
  generalize hB : T 6 (g + g) = B at b b1Impl
  have B1Impl : (1 : ℝ) ≤ B := Nat.one_le_cast.2 b1Impl
  have k : ∀ J : Finset ι, ∃ v u : ι → AlgebraicClosureCarrier, (∀ j, affineHeightImpl ![1, v j] ≤ B ^ J.card * H) ∧
      P AlgebraicClosureCarrier (Sum.elim c fun j => if j ∈ J then v j else u j) := fun J => by
    induction J using Finset.induction_on with
    | empty => exact ⟨fun _ => (0 : ℕ), x, fun _ => (affineHeightLeAdd_2 0).trans (by simpa using H1), by simpa using pxImpl⟩
    | insert i J n ih =>
      obtain ⟨v, u, h, s⟩ := ih
      rw [Finset.card_insert_of_notMem n, pow_succ', mul_assoc]
      have t1 : H ≤ B ^ J.card * H := le_mul_of_one_le_left H0 (one_le_pow₀ B1Impl)
      generalize (B : ℝ) ^ J.card * H = H' at h t1 ⊢
      obtain ⟨a, a1, w, a2⟩ := ackMembership (g := g + g) (c := Sum.elim c v) (a := u i) (P := fun Ω _ p => ∃ w : ι → Ω, P Ω (Sum.elim
          (fun j => p (some (inl j))) fun j => if j = i then p none else if j ∈ J then p (some (inr j)) else w j))
        (by rw [Fintype.card_sum]; omega) (differentiableOnGtEval.mono (show g + card ι ≤ g + g by omega) (differentiableOnGtEval.iff (fun Ω _ p => exists_congr fun u =>
          (congrArg (P Ω) (_root_.funext fun j => by
            rcases j with j | j
            · rfl
            · simp only [Function.comp_apply, elim_inr]; split_ifs <;> rfl)).to_iff)
          (differentiableOnGtEval.ex (differentiableOnGtEval.supportEqAlgebraMap (γ' := Option (γ ⊕ ι) ⊕ ι) (Sum.elim (fun j => inl (some (inl j)))
            fun j => if j = i then inl none else if j ∈ J then inl (some (inr j)) else inr j) derivationSubmodule)))) (H1.trans t1)
        (by rintro (j | j); exacts [(hc j).trans t1, h j])
        ⟨u, (congrArg (fun z => P AlgebraicClosureCarrier (Sum.elim c z)) (_root_.funext fun j => by by_cases z : j = i <;> simp [z, n])).mp s⟩
      refine ⟨fun j => if j = i then a else v j, w, fun j => ?_, (congrArg (fun z => P AlgebraicClosureCarrier (Sum.elim c z)) (_root_.funext fun j => ?_)).mp a2⟩
      · beta_reduce
        split_ifs
        exacts [hB ▸ a1, (h j).trans (le_mul_of_one_le_left (H0.trans t1) B1Impl)]
      by_cases z : j = i <;> simp [z]
  obtain ⟨v, u, h, s⟩ := k Finset.univ
  refine ⟨v, by simpa using s, fun j => (h j).trans (mul_le_mul_of_nonneg_right ?_ H0)⟩
  exact_mod_cast (Nat.pow_le_pow_right b1Impl (by rw [Finset.card_univ]; omega)).trans b
theorem linearIndependentGtSubmodule {v : α → AlgebraicClosureCarrier} (h : affineHeightImpl v ≤ H) : ∃ s : AlgebraicClosureCarrier, s ≠ 0 ∧ ∀ i, affineHeightImpl ![1, (s • v) i] ≤ H := by
  by_cases z : v = 0
  · exact ⟨1, one_ne_zero, fun i => le_trans (by simpa [z, MaxSizeSynthInstanceTheory.S] using MaxSizeSynthInstanceTheory.S.aevalIff (H := H)) ((affineHeightNonneg v).trans h)⟩
  obtain ⟨m, m0⟩ := Function.ne_iff.1 z
  refine ⟨(v m)⁻¹, inv_ne_zero m0, fun i => le_trans (le_of_eq (congrArg affineHeightImpl (_root_.funext fun k => ?_)))
    ((MaxSizeSynthInstanceTheory.intermediateFieldGt ((v m)⁻¹ • v) ![m, i]).trans ((affineHeightIdentity v (inv_ne_zero m0)).trans_le h))⟩
  fin_cases k
  exacts [(inv_mul_cancel₀ m0).symm, rfl]

variable [DecidableEq ι] [DecidableEq β] (a₀ : α)
def IsSymmSubCondition {R : Type} [CommRing R] (z : σ × (α ⊕ β ⊕ β) ⊕ subfieldInProof_2 ι α β δ t → R) : ((β × β) ⊕ (ι × ι)) ⊕ σ × ((ι × α) ⊕ (ι × ι) ⊕ ι) → R :=
  Sum.elim (subalgebraInProof_4 a₀ (z ∘ inr)) fun p => E a₀ (z ∘ inr) (fun a => z (inl (p.1, inl a))) (fun l => z (inl (p.1, inr (inl l))))
    (fun l => z (inl (p.1, inr (inr l)))) p.2
theorem mvPolynomialIdentity_88 {R : Type} [CommRing R] (z : σ × (α ⊕ β ⊕ β) ⊕ subfieldInProof_2 ι α β δ t → R) (k) :
    aeval z (IsSymmSubCondition a₀ (X : _ → MvPolynomial _ ℤ) k) = IsSymmSubCondition a₀ z k := by
  rcases k with k | k <;> simp only [IsSymmSubCondition, elim_inl, elim_inr, applyIteMvPolynomialEq, rangeIdentityGermFilterEq, Function.comp_def, aeval_X]
theorem padicIntDistinct (h : card ι ≤ n) (hd : d ≤ n) (n0 : 0 < n) : card (Fin d → ι) ≤ n ^ n := by
  rw [Fintype.card_fun, Fintype.card_fin]
  exact (Nat.pow_le_pow_left h d).trans (Nat.pow_le_pow_right n0 hd)
theorem boundedDegree_91 (h : card ι ≤ n) (ha : card α ≤ n) (hb : card β ≤ n) (hd : δ ≤ n) (ht : t ≤ n) (n0 : 0 < n) (k) :
    Bounded (4 * (n ^ n + (n + 2) * (n + 2))) (IsSymmSubCondition (σ := σ) (ι := ι) (β := β) (δ := δ) (t := t) a₀ X k) := by
  have i : ∀ (p : Prop) [Decidable p] g, Bounded g (if p then 1 else 0 : MvPolynomial (σ × (α ⊕ β ⊕ β) ⊕ subfieldInProof_2 ι α β δ t) ℤ) :=
    fun p _ g => by split_ifs; exacts [boundedDegree_14 g.zero_le boundedDegreeMvPolynomial_10, boundedDegreeMvPolynomial_7]
  have u : ∀ a (q : β → σ × (α ⊕ β ⊕ β) ⊕ subfieldInProof_2 ι α β δ t) j, Bounded (n + 2) (mvPolynomialEqDet a (X ∘ inr) (fun l => X (q l)) j) := fun a q j =>
    boundedDegree_14 (by omega) (boundedDegreeCard_2 fun l => boundedDegree_19 (boundedDegreeMvPolynomial_9 _) (boundedDegreeMvPolynomial_9 _)).1
  have w : ∀ {d} (c : (Fin d → ι) → σ × (α ⊕ β ⊕ β) ⊕ subfieldInProof_2 ι α β δ t) v, d ≤ n → (∀ j, Bounded (n + 2) (v j)) →
      Bounded (n ^ n + (n + 2) * (n + 2)) (derivMemW (fun ω => X (c ω)) v) := fun {d} c v l hvImpl =>
    boundedDegree_14 (by have := padicIntDistinct h l n0; rw [Fintype.card_fin]; nlinarith) (boundedDegreeCard_2 fun ω => boundedDegree_19 (boundedDegreeMvPolynomial_9 _) (boundedDegreeCard_2 fun k => hvImpl _).2).1
  generalize n ^ n = N at w ⊢
  rcases k with (⟨l, l'⟩ | ⟨l, l'⟩) | ⟨s, ⟨l, l'⟩ | ⟨l, l'⟩ | l⟩
  · exact boundedDegree_14 (by have := Nat.mul_le_mul h ha; rw [Fintype.card_prod]; nlinarith) (boundedDegree_23 (boundedDegreeCard_2 fun p => boundedDegree_19 (boundedDegreeMvPolynomial_9 _) (boundedDegreeMvPolynomial_9 _)).1 (i _ _))
  · exact boundedDegree_14 (by nlinarith) (boundedDegree_23 (boundedDegreeCard_2 fun p => boundedDegree_19 (boundedDegreeMvPolynomial_9 _) (boundedDegreeMvPolynomial_9 _)).1 (i _ _))
  · exact boundedDegree_14 (by nlinarith) (boundedDegree_23 (boundedDegree_19 (boundedDegreeMvPolynomial_9 _) (u _ _ _)) (boundedDegree_19 (boundedDegreeMvPolynomial_9 _) (u _ _ _)))
  · exact boundedDegree_14 (by nlinarith) (boundedDegree_23 (boundedDegree_19 (w _ _ hd (u _ _)) (u _ _ _)) (boundedDegree_19 (w _ _ hd (u _ _)) (u _ _ _)))
  · exact boundedDegree_14 (by nlinarith) (boundedDegree_23 (g := 3 * (N + (n + 2) * (n + 2))) (boundedDegree_14 (by nlinarith) (boundedDegree_20 (u _ _ _) _))
      (boundedDegree_14 (by nlinarith) (boundedDegreeCard_2 fun j => boundedDegree_19 (w _ _ ht (u _ _)) (w _ _ hd (u _ _))).1))
theorem expLeY : 4 * (n ^ n + (n + 2) * (n + 2)) ≤ T 9 n ∧ 4 * ((n + 2) * (n + 2) * (n ^ n + (n + 2))) ≤ T 9 n := by
  have r : ∀ j, Le j (T 0 n) (n + 2) := fun j => .subInProof_2 ((Nat.add_le_add_left (by omega) n).trans (xBound 0 _))
  have r' : Le 2 (T 0 n) (n ^ n) := (Le.subInProof_2 (j := 0) (xBound_2 0 n)).pow (.subInProof_2 (xBound_2 0 n))
  exact ⟨cMFieldProperties 4 0 ((Le.ackBound (j := 3) (a := 4)).mul (r'.add ((r 1).mul (r 1)))),
    cMFieldProperties 5 0 ((Le.ackBound (j := 4) (a := 4)).mul (((r 2).mul (r 2)).mul (r'.add (r 2))))⟩
theorem l2Impl (h : card ι ≤ n) (ha : card α ≤ n) (hb : card β ≤ n) (hd : δ ≤ n) (ht : t ≤ n) (hs : card σ ≤ n) (n0 : 0 < n) :
    card (σ × (α ⊕ β ⊕ β)) + card (subfieldInProof_2 ι α β δ t) ≤ T 9 n := by
  refine le_trans ?_ expLeY.2
  have a := padicIntDistinct h hd n0
  have b := padicIntDistinct h ht n0
  simp only [Fintype.card_prod, Fintype.card_sum]
  generalize n ^ n = N at a b ⊢
  calc _ ≤ n * (n + (n + n)) + (n * (n * n) + (n * (n * n) + (n * n + (n * N + n * (n * N))))) := by gcongr
    _ ≤ _ := by ring_nf; omega
theorem valueEqZero_1404 (h : card ι ≤ n) (ha : card α ≤ n) (hb : card β ≤ n) (hd : δ ≤ n) (ht : t ≤ n) (n0 : 0 < n) :
    EqvAddSubmonoidCondition (T 9 n) fun Ω _ (z : σ × (α ⊕ β ⊕ β) ⊕ subfieldInProof_2 ι α β δ t → Ω) => ∀ k, IsSymmSubCondition a₀ z k = 0 := by
  classical
  refine differentiableOnGtEval.iff (fun Ω _ z => ?_) (dimIdentity (R := Finset.univ.image (IsSymmSubCondition a₀ X)) fun r m => ?_)
  · simp only [Finset.forall_mem_image, Finset.mem_univ, forall_true_left, mvPolynomialIdentity_88]
  · obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 m
    exact boundedDegree_14 expLeY.1 (boundedDegree_91 a₀ h ha hb hd ht n0 k)
theorem aevalIdentity_348 {R : Type} [CommRing R] (p : σ → α → R) (q q' : σ → β → R) (y : subfieldInProof_2 ι α β δ t → R) :
    (∀ k, IsSymmSubCondition a₀ (Sum.elim (fun k => Sum.elim (p k.1) (Sum.elim (q k.1) (q' k.1)) k.2) y) k = 0) ↔
      (∀ k, subalgebraInProof_4 a₀ y k = 0) ∧ ∀ s k, E a₀ y (p s) (q s) (q' s) k = 0 := Sum.forall.trans (and_congr .rfl Prod.forall)
theorem cardDistinct (h : card ι ≤ n) (ha : card α ≤ n) (hb : card β ≤ n) (hd : δ ≤ n) (ht : t ≤ n) (hs : card σ ≤ n) (n0 : 0 < n) (H1 : 1 ≤ H)
    {p : σ → α → AlgebraicClosureCarrier} {q q' : σ → β → AlgebraicClosureCarrier} (hp : ∀ s, affineHeightImpl (p s) ≤ H) (hq : ∀ s, affineHeightImpl (q s) ≤ H) (hq' : ∀ s, affineHeightImpl (q' s) ≤ H)
    {y : subfieldInProof_2 ι α β δ t → AlgebraicClosureCarrier} (e0 : ∀ k, subalgebraInProof_4 a₀ y k = 0) (e : ∀ s k, E a₀ y (p s) (q s) (q' s) k = 0) : ∃ y : subfieldInProof_2 ι α β δ t → AlgebraicClosureCarrier,
      (∀ k, subalgebraInProof_4 a₀ y k = 0) ∧ (∀ s k, E a₀ y (p s) (q s) (q' s) k = 0) ∧ ∀ i, affineHeightImpl ![1, y i] ≤ (T 20 n : ℕ) * H := by
  choose a a0 a1 using fun s => linearIndependentGtSubmodule (hp s)
  choose b b0Impl b1Impl using fun s => linearIndependentGtSubmodule (hq s)
  choose c c0 c1 using fun s => linearIndependentGtSubmodule (hq' s)
  have w := aevalIdentity_348 (ι := ι) (δ := δ) (t := t) a₀ (fun s => a s • p s) (fun s => b s • q s) fun s => c s • q' s
  obtain ⟨z, z1Impl, z2Impl⟩ := elimLeMul_2 (l2Impl h ha hb hd ht hs n0) (valueEqZero_1404 a₀ h ha hb hd ht n0) H1
    (by rintro ⟨s, i | i | i⟩; exacts [a1 s i, b1Impl s i, c1 s i]) ((w y).2 ⟨e0, fun s k => valueEqZero_418 a₀ y (e s k) _ _ _⟩)
  refine ⟨z, ((w z).1 z1Impl).1, fun s k => ?_, fun i => (z2Impl i).trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le.2 (addBound_16 (j := 10) (k := 9) le_rfl)) (zero_le_one.trans H1))⟩
  have := valueEqZero_418 a₀ z (((w z).1 z1Impl).2 s k) (a s)⁻¹ (b s)⁻¹ (c s)⁻¹
  rwa [inv_smul_smul₀ (a0 s), inv_smul_smul₀ (b0Impl s), inv_smul_smul₀ (c0 s)] at this

theorem affineHeightGt (u : ι → AlgebraicClosureCarrier) : affineHeightImpl (fun ω : Fin d → ι => ∏ k, u (ω k)) ≤ d * affineHeightImpl u := by
  induction d with
  | zero => simpa using (affineHeightEqZero (ι := Fin 0 → ι) 1).le
  | succ d ih =>
    have := ImpHidingTheory.ht.mul (u ∘ fun ω : Fin (d + 1) → ι => ω 0) ((fun ω : Fin d → ι => ∏ k, u (ω k)) ∘ Fin.tail)
    have a := MaxSizeSynthInstanceTheory.intermediateFieldGt u fun ω : Fin (d + 1) → ι => ω 0
    have b := MaxSizeSynthInstanceTheory.intermediateFieldGt (fun ω : Fin d → ι => ∏ k, u (ω k)) (Fin.tail : (Fin (d + 1) → ι) → _)
    simp only [Fin.prod_univ_succ]
    push_cast
    exact this.trans (by linarith)
theorem polynomialIdentity_2 {y : subfieldInProof_2 ι α β δ t → AlgebraicClosureCarrier} {m : ℕ} (hy : ∀ i, affineHeightImpl ![1, y i] ≤ m * H) {u v : ι → AlgebraicClosureCarrier}
    (h : ∀ i, u i ^ (t + δ) = ∑ j, germFilter y u i j * v j) :
    δ * affineHeightImpl u ≤ card (ι × (Fin t → ι)) + card (ι × ι × (Fin t → ι)) * (m * H) + affineHeightImpl v := by
  have a := ImpHidingTheory.ht.lin (fun p => y (inr (inr (inr (inr p))))) ((fun ω : Fin t → ι => ∏ k, u (ω k)) ∘ Prod.snd * v ∘ Prod.fst)
  have b := ImpHidingTheory.ht.mul ((fun ω : Fin t → ι => ∏ k, u (ω k)) ∘ Prod.snd) (v ∘ Prod.fst)
  have c := MaxSizeSynthInstanceTheory.intermediateFieldGt (fun ω : Fin t → ι => ∏ k, u (ω k)) (Prod.snd : ι × _ → _)
  have e := MaxSizeSynthInstanceTheory.intermediateFieldGt v (Prod.fst : ι × (Fin t → ι) → _)
  have f := affineHeightGt (d := t) u
  have k := MaxSizeSynthInstanceTheory.inlIdentity (x := fun p => y (inr (inr (inr (inr p))))) fun p => hy _
  have l := affineHeightIdentity_4 u (t + δ)
  simp only [h, germFilter, derivMemW, Finset.sum_mul, mul_assoc] at l
  simp only [Fintype.sum_prod_type, Pi.mul_apply, Function.comp_apply, l] at a
  push_cast at a
  linarith
theorem fixedFieldMemIcc {a : ℕ → ℝ} {C : ℝ} (h : ∀ n, 2 * a n ≤ C + a (n + 1)) {m : ℕ} (l : m < n) (e : a n ≤ a m) : a 0 ≤ C := by_contra fun z => by
  have : ∀ n, C < a n := fun n => by
    induction n with
    | zero => exact not_le.1 z
    | succ n ih => linarith [h n]
  exact e.not_gt (strictMono_nat_of_lt_succ (fun n => by linarith [h n, this n]) l)

end
end SmallPointsDescent.OfNatLeCastLeOfAddLeAddRightTheory
