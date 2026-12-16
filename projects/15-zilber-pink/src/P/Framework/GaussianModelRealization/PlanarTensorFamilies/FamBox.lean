module

public import P.Framework.GaussianModelRealization.PlanarTensorFamilies.ProductSubmodules
public import P.Framework.GaussianModelRealization.PlanarTensorFamilies.PolynomialBound2
import P.Framework.GaussianModelRealization.PlanarTensorFamilies.SSupBound2

@[expose] public section

open Finset
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.IteNeRightIffFlatTheory
open kroneckerMapTraceEnd SumFiberwiseProdNeZeroIffTheory
open Flat (Vleft)

theorem vleftBound_8 {V : Type} {X : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
    (F : Flat) {Γ I : Type} [Group Γ] [Fintype I] [DecidableEq I] [MulAction Γ I]
    [MulAction.IsPretransitive Γ I] (ρ : ∀ v, Γ →* Equiv.Perm (X v)) {T : (∀ v, X v) → ℚ}
    (h0 : T ≠ 0) (hT : ∀ g x, T (fun v => ρ v g (x v)) = T x) {wt : ∀ v, X v → ℝ}
    (hw : ∀ v g x, wt v (ρ v g x) = wt v x) (S : Finset V)
    (hS : ∀ v ∉ S, ∀ x a, T (Function.update x v a) = T x) (hS' : ∀ v ∉ S, ∀ a, wt v a = 0)
    {u : V} (hu : u ∈ S) (c : ∀ v, X v → I) (hc : ∀ g x, c u (ρ u g x) = g • c u x) (y : V → EuclideanPlane)
    (q : V) : (polynomialGNonneg F.toTensorValuation y).sSupInProof_2 T wt + ((Vleft fun v : (insert q S : Finset V) => y v) -
      Vleft fun v : S => y v) * Real.log (Fintype.card I) ≤
      (polynomialGNonneg F.toTensorValuation y).sSupInProof_2 (rationalInProof {u} q c T) fun v a => wt v a.1 := by
  classical
  rw [← le_sub_iff_add_le]
  refine (polynomialGNonneg F.toTensorValuation y).sSupLeB h0 wt fun n τ hτ => ?_
  set b : V → ℝ := fun v => ∑ l, wt v l * (τ v l : ℝ)
  have hPCImpl : IsRationalTensorRestriction (zMemRange (fun _ a => a) T n τ) (aevalEqRange T wt n b) :=
    prodBooleOneMul (fun v a => IteNeRightIffCondition a (τ v)) (fun _ a => a) (fun x hx => by
      beta_reduce at hx
      have hs : ∀ v, ∑ i, wt v (x v i) = b v := fun v => (hx v).supportEqHeight (wt v)
      simp [unfoldGt, aevalEqRange, hx, hs])
      fun x hx => (valueNeZero_40 hx).1
  have hC0Impl := hPCImpl.lamNeZero hτ
  haveI : MulAction.IsPretransitive (Fin n → Γ) (Fin n → I) :=
    ⟨fun x x' => ⟨_, funext fun i => (MulAction.exists_smul_eq Γ (x i) (x' i)).choose_spec⟩⟩
  have hSn : ∀ v ∉ S, ∀ (x : ∀ v, Fin n → X v) a, aevalEqRange T wt n b (Function.update x v a) =
      aevalEqRange T wt n b x := by
    intro v hvImpl x a
    have hs : ∀ w, ∑ i, wt w (Function.update x v a w i) = ∑ i, wt w (x w i) := fun w => by
      rcases eq_or_ne w v with rfl | h
      · simp [hS' _ hvImpl]
      · rw [Function.update_of_ne h]
    have hp : tensorPower n T (Function.update x v a) = tensorPower n T x := prod_congr rfl fun i _ => by
      show T (fun w => Function.update x v a w i) = T fun w => x w i
      rw [show (fun w => Function.update x v a w i) = Function.update (fun w => x w i) v (a i) from
        funext fun w => Function.apply_update (fun w (z : Fin n → X w) => z i) x v a w, hS v hvImpl]
    simp only [aevalEqRange, hs, hp]
  have h2 := polynomialBound_4 F (fun v => MonoidHom.mk' (fun g : Fin n → Γ =>
      Equiv.piCongrRight fun i => ρ v (g i)) fun g g' => by ext; simp [Equiv.Perm.mul_apply])
    (aevalEqRange T wt n b) hC0Impl (fun g x => by simp [aevalEqRange, tensorPower, hw, hT]) S hSn hu (fun v a i => c v (a i))
    (fun g x => funext fun i => by simp [hc, Pi.smul_apply']) y q
  have hsup : ∀ z, rationalInProof {u} q (fun v a i => c v (a i)) (aevalEqRange T wt n b) z ≠ 0 →
      ∀ v, ∑ i, wt v ((z v).1 i) = b v := fun z hz v => by_contra fun hvImpl => hz (by
        simp only [rationalInProof, aevalEqRange]; split_ifs with h1 h2 <;> first | rfl | exact absurd (h2 v) hvImpl)
  have h3 := (polynomialGNonneg F.toTensorValuation y).addLeSSup_2
    ((sumEqSingleMemUniv (c := c) (singleton_nonempty u) (by simp) q).lamNeZero h0) (fun v a => wt v a.1)
    ((sumEqSingleMemUniv (singleton_nonempty u) (by simp) q).lamNeZero hC0Impl)
    (fun v (z : (Fin n → X v) × (Fin n → I)) => ∑ i, wt v (z.1 i) = b v)
    (fun _ z i => (z.1 i, z.2 i))
    (fun z hz => by
      beta_reduce at hz; rw [prodIteZeroFunextIffGt]; simp [rationalInProof, aevalEqRange, hz])
    hsup (w := ∑ v, b v) fun z hz => (sum_congr rfl fun v _ => (hsup z hz v).symm).le
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow] at h2
  have h1 := F.toTensorValuation.finrankBound hPCImpl y
  simp only [polynomialGNonnegEqPolynomial] at h3 ⊢
  have h4 : gNonneg wt τ = ∑ v, b v := rfl
  linarith

variable (F : Flat) (a : kroneckerMapTraceEnd) {M Q : Type} [Fintype M] [Fintype Q] [DecidableEq Q] (v₀ : a.V)
  (c : a.X v₀ → M)
  (q : Q → EuclideanPlane)

open Classical in
def inrInl_37 (D : Finset Q) (z : ∀ v, (a.recGt v₀ c q).X v) : ℚ :=
  if ∀ p ∈ D, z (.inr p) = c (z (.inl v₀)) then a.T fun v => z (.inl v) else 0

def disjSumInProof (S : Finset a.V) (D : Finset Q) : Finset (a.recGt v₀ c q).V := S.disjSum D

private theorem inrEqInl_5 {D : Finset Q} {z : ∀ v, (a.recGt v₀ c q).X v}
    (h : inrInl_37 a v₀ c q D z ≠ 0) : ∀ p ∈ D, z (.inr p) = c (z (.inl v₀)) :=
  fun p hp => by_contra fun hn => h (by rw [inrInl_37, if_neg fun h' => hn (h' p hp)])

theorem inlIdentity_6 (z : ∀ v, (a.recGt v₀ c q).X v) :
    (a.recGt v₀ c q).supportLeUniv z = a.supportLeUniv fun v => z (.inl v) := by
  unfold kroneckerMapTraceEnd.supportLeUniv
  congr 1
  exact (Fintype.sum_sum_type _).trans (by simp [kroneckerMapTraceEnd.recGt])

theorem inrInlIdentity_4 : inrInl_37 a v₀ c q univ = (a.recGt v₀ c q).T := by
  funext z; simp only [inrInl_37, kroneckerMapTraceEnd.recGt]; congr 1; simp

open Classical in
theorem inrInlEqInr_2 (D : Finset Q) (p : Q) (z : ∀ v, (a.recGt v₀ c q).X v) :
    inrInl_37 a v₀ c q (insert p D) z =
    if z (.inr p) = c (z (.inl v₀)) then inrInl_37 a v₀ c q D z else 0 := by
  simp [inrInl_37, ite_and]

theorem disjSumEqInsert (S : Finset a.V) (D : Finset Q) (p : Q) :
    disjSumInProof a v₀ c q S (insert p D) = insert (.inr p) (disjSumInProof a v₀ c q S D) := by
  unfold disjSumInProof kroneckerMapTraceEnd.recGt
  ext (v | v) <;> simp

theorem vleftIdentity_7 (S : Finset a.V) :
    (Vleft fun v : disjSumInProof a v₀ c q S ∅ => (a.recGt v₀ c q).y v) = Vleft fun v : S => a.y v :=
  vleftIdentity_2 _ _ (by ext; unfold disjSumInProof kroneckerMapTraceEnd.recGt; simp [Sum.exists])

theorem vleftIdentity_10 (S : Finset a.V) :
    (Vleft fun v : disjSumInProof a v₀ c q S univ => (a.recGt v₀ c q).y v) =
      Vleft (Sum.elim (fun v : S => a.y v) q) :=
  vleftIdentity_2 _ _ (by ext; unfold disjSumInProof kroneckerMapTraceEnd.recGt; simp [Sum.exists])

theorem inrInl_38 (D : Finset Q) (m₀ : ∀ p ∉ D, M) :
    a.MatrixTranslateIsSymmPhaseCases ((a.recGt v₀ c q).evalIffShift (inrInl_37 a v₀ c q D)) := by
  refine MatrixTranslateIsSymmPhaseCases.eqvInProof_13 ⟨a.V ⊕ Q, Sum.elim a.y q, Sum.inl, id, fun _ => rfl, fun _ => rfl,
    fun z x x' => Sum.elim (fun v => x' (.inl v) = x v)
      (fun p => ∀ hp : p ∉ D, x' (.inr p) = m₀ p hp) z,
    ?_⟩ ?_ ?_ ?_
  · rintro (v | p) x₁ x₂ x₁' x₂' h h'
    · simp [h v rfl, h' (.inl v) rfl]
    · simp [h' (.inr p) rfl]
  · intro x x' h0 hA
    obtain rfl : (fun v => x' (.inl v)) = x := funext fun v => hA (.inl v)
    exact ⟨(if_pos (inrEqInl_5 a v₀ c q h0)).symm, (inlIdentity_6 a v₀ c q x').ge⟩
  · intro x x₁ x₂ h1 h2 hA1 hA2
    ext (v | p)
    · exact Eq.trans (hA1 (.inl v)) (Eq.symm (hA2 (.inl v)))
    · by_cases hp : p ∈ D
      · rw [inrEqInl_5 a v₀ c q h1 p hp, inrEqInl_5 a v₀ c q h2 p hp]
        exact congrArg c (Eq.trans (hA1 (.inl v₀)) (Eq.symm (hA2 (.inl v₀))))
      · exact Eq.trans (hA1 (.inr p) hp) (Eq.symm (hA2 (.inr p) hp))
  · intro x hx
    refine ⟨fun | .inl v => x v | .inr p => if hp : p ∈ D then c (x v₀) else m₀ p hp, ?_, ?_⟩
    · simp only [kroneckerMapTraceEnd.evalIffShift]
      rwa [inrInl_37, if_pos fun p hp => by simp [hp]; rfl]
    · rintro (v | p)
      exacts [rfl, fun hp => dif_neg hp]

theorem inrInlNeZero (h0 : a.T ≠ 0) (D : Finset Q) : inrInl_37 a v₀ c q D ≠ 0 := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 h0
  refine Function.ne_iff.2 ⟨fun | .inl v => x v | .inr _ => c (x v₀), ?_⟩
  simp [inrInl_37]
  exact ⟨fun _ _ => rfl, hx⟩

theorem inrInlUniv : a.MatrixTranslateIsSymmPhaseCases (a.recGt v₀ c q) := by
  have := inrInl_38 a v₀ c q univ fun p hp => (hp (mem_univ p)).elim
  rwa [inrInlIdentity_4] at this

def inrInl_39 (D : Finset Q) : ℝ := ((a.recGt v₀ c q).evalIffShift (inrInl_37 a v₀ c q D)).zMod_7 F

private theorem inrInlEqPolynomialGNonneg (D : Finset Q) : inrInl_39 F a v₀ c q D =
    (polynomialGNonneg F.toTensorValuation (a.recGt v₀ c q).y).sSupInProof_2 (inrInl_37 a v₀ c q D) (a.recGt v₀ c q).wt + a.finsuppStrictBound := rfl

theorem inrInlIdentity_3 (h0 : a.T ≠ 0) : inrInl_39 F a v₀ c q ∅ = a.zMod_7 F := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 h0
  have h1 : ((a.recGt v₀ c q).evalIffShift (inrInl_37 a v₀ c q ∅)).MatrixTranslateIsSymmPhaseCases a :=
    MatrixTranslateIsSymmPhaseCases.finiteRangeBddAbove Sum.inl (fun _ => rfl) (fun _ _ => True) (fun _ x => x)
      (fun z _ => if_pos (by simp))
      (fun _ _ _ => trivial) fun z _ => (inlIdentity_6 a v₀ c q z).le
  exact le_antisymm (MatrixTranslateIsSymmPhaseCases.zModBound F h1 (inrInlNeZero a v₀ c q h0 ∅))
    (MatrixTranslateIsSymmPhaseCases.zModBound F (inrInl_38 a v₀ c q ∅ fun _ _ => c (x v₀)) h0)

theorem inrInlIdentity_2 : inrInl_39 F a v₀ c q univ = (a.recGt v₀ c q).zMod_7 F := by
  rw [inrInl_39, inrInlIdentity_4]; rfl

variable (c : ∀ v, a.X v → M)

def famBox_2 : ∀ v, (a.recGt v₀ (c v₀) q).X v → M := Sum.rec c fun _ m => m

theorem inrInlBound_11 (h0 : a.T ≠ 0) (S : Finset a.V)
    (hc : ∀ x, a.T x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, c u (x u) = c v (x v))
    (h₀ : v₀ ∈ S) (D : Finset Q) (p : Q) :
    inrInl_39 F a v₀ (c v₀) q (insert p D) ≤ inrInl_39 F a v₀ (c v₀) q D +
      ((Vleft fun v : disjSumInProof a v₀ (c v₀) q S (insert p D) => (a.recGt v₀ (c v₀) q).y v) -
        Vleft fun v : disjSumInProof a v₀ (c v₀) q S D => (a.recGt v₀ (c v₀) q).y v) *
        Real.log (Fintype.card M) := by
  classical
  have flagInProof : ∀ z, inrInl_37 a v₀ (c v₀) q D z ≠ 0 → ∀ u ∈ disjSumInProof a v₀ (c v₀) q S D,
      famBox_2 a v₀ q c u (z u) = c v₀ (z (.inl v₀)) := by
    rintro z hz (v | p') hu
    · exact hc (fun v => z (.inl v)) (fun h' => hz (by rw [inrInl_37, h', ite_self]))
        v (inl_mem_disjSum.1 hu) v₀ h₀
    · exact inrEqInl_5 a v₀ (c v₀) q hz p' (inr_mem_disjSum.1 hu)
  have hf : ∀ z, inrInl_37 a v₀ (c v₀) q (insert p D) z = rationalInProof (disjSumInProof a v₀ (c v₀) q S D) (.inr p)
      (famBox_2 a v₀ q c) (inrInl_37 a v₀ (c v₀) q D) fun v => (z v, famBox_2 a v₀ q c v (z v)) := by
    intro z
    simp only [inrInlEqInr_2, rationalInProof]
    split_ifs with hA hB hB
    · rfl
    · by_contra hz; exact hB fun u hu => (flagInProof z hz u hu).trans hA.symm
    · exact (hA (hB _ (inl_mem_disjSum.2 h₀)).symm).elim
    · rfl
  have h1 := (polynomialGNonneg F.toTensorValuation (a.recGt v₀ (c v₀) q).y).sSupBound_2
    (fun v x => (x, famBox_2 a v₀ q c v x)) hf
    (inrInlNeZero a v₀ (c v₀) q h0 _) (ws := (a.recGt v₀ (c v₀) q).wt)
    (wt := fun v x => (a.recGt v₀ (c v₀) q).wt v x.1) fun _ _ => le_rfl
  have h2 := SumFiberwiseProdNeZeroIffTheory.sSupBound_6 F.toTensorValuation (S := disjSumInProof a v₀ (c v₀) q S D) (c := famBox_2 a v₀ q c)
    (inrInlNeZero a v₀ (c v₀) q h0 D) (a.recGt v₀ (c v₀) q).y (a.recGt v₀ (c v₀) q).wt
    ⟨.inl v₀, inl_mem_disjSum.2 h₀⟩
    (fun x hx u hu v hvImpl => (flagInProof x hx u hu).trans (flagInProof x hx v hvImpl).symm)
    (.inr p)
  rw [vleftIdentity F, vleftIdentity F, ← disjSumEqInsert] at h2
  simp only [inrInlEqPolynomialGNonneg]
  linarith

theorem vleftBound_5 (h0 : a.T ≠ 0) (S : Finset a.V)
    (hc : ∀ x, a.T x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, c u (x u) = c v (x v))
    (h₀ : v₀ ∈ S) : (a.recGt v₀ (c v₀) q).zMod_7 F ≤ a.zMod_7 F +
      (Vleft (Sum.elim (fun v : S => a.y v) q) - Vleft fun v : S => a.y v) *
      Real.log (Fintype.card M) := by
  rw [← inrInlIdentity_2, ← vleftIdentity_10 a v₀ (c v₀) q S]
  induction (univ : Finset Q) using Finset.induction_on with
  | empty => rw [inrInlIdentity_3 F a v₀ _ q h0, vleftIdentity_7]; simp
  | @insert p D _ ih => linarith [inrInlBound_11 F a v₀ q c h0 S hc h₀ D p]

section
variable {Γ : Type} [Group Γ] [MulAction Γ M] [MulAction.IsPretransitive Γ M]
  (ρ : ∀ v, Γ →* Equiv.Perm (a.X v))
  (h0 : a.T ≠ 0) (hT : ∀ g x, a.T (fun v => ρ v g (x v)) = a.T x)
  (hw : ∀ v g x, a.wt v (ρ v g x) = a.wt v x)
  (hc : ∀ g x, c v₀ (ρ v₀ g x) = g • c v₀ x)
include h0 hT hw hc

theorem inrInlBound_7 (D : Finset Q) {p : Q} (hp : p ∉ D) : inrInl_39 F a v₀ (c v₀) q D +
    ((Vleft fun v : disjSumInProof a v₀ (c v₀) q univ (insert p D) => (a.recGt v₀ (c v₀) q).y v) -
      Vleft fun v : disjSumInProof a v₀ (c v₀) q univ D => (a.recGt v₀ (c v₀) q).y v) *
      Real.log (Fintype.card M) ≤
    inrInl_39 F a v₀ (c v₀) q (insert p D) := by
  classical
  have hInrIdentity_5 : ∀ x x' : ∀ v, (a.recGt v₀ (c v₀) q).X v, (∀ v, x (.inl v) = x' (.inl v)) →
      (∀ p ∈ D, x (.inr p) = x' (.inr p)) →
      inrInl_37 a v₀ (c v₀) q D x = inrInl_37 a v₀ (c v₀) q D x' := by
    intro x x' h1 h2
    simp +contextual [inrInl_37, h1, h2]
  let ρ' : ∀ v, Γ →* Equiv.Perm ((a.recGt v₀ (c v₀) q).X v) := fun
    | .inl v => ρ v
    | .inr _ => MulAction.toPermHom Γ M
  let f : ∀ v, (a.recGt v₀ (c v₀) q).X v × M → (a.recGt v₀ (c v₀) q).X v := fun
    | .inl _ => Prod.fst
    | .inr p' => fun x => if p' = p then x.2 else x.1
  have h1 := vleftBound_8 F ρ' (inrInlNeZero a v₀ (c v₀) q h0 D) (fun g x => by
      unfold inrInl_37
      congr 1
      · refine propext (forall₂_congr fun p' _ => ?_)
        show g • @id M (x (.inr p')) = c v₀ (ρ v₀ g (x (.inl v₀))) ↔ _
        exact (Eq.congr_right (hc g _)).trans (smul_left_cancel_iff g)
      · exact hT g fun v => x (.inl v)) (wt := (a.recGt v₀ (c v₀) q).wt)
    (by rintro (v | _) g x; exacts [hw v g x, rfl]) (disjSumInProof a v₀ (c v₀) q univ D)
    (by
      rintro (v | p') hvImpl x m
      · exact (hvImpl (inl_mem_disjSum.2 (mem_univ v))).elim
      · exact hInrIdentity_5 _ _ (fun v => Function.update_of_ne Sum.inl_ne_inr _ _) fun p'' hp'' =>
          Function.update_of_ne (fun h => hvImpl (inr_mem_disjSum.2 (by cases h; exact hp''))) _ _)
    (by rintro (v | _) hvImpl m; exacts [(hvImpl (inl_mem_disjSum.2 (mem_univ v))).elim, rfl])
    (inl_mem_disjSum.2 (mem_univ v₀)) (famBox_2 a v₀ q c) hc (a.recGt v₀ (c v₀) q).y (.inr p)
  have hR := (sumEqSingleMemUniv (c := famBox_2 a v₀ q c) (singleton_nonempty (Sum.inl v₀))
    (fun _ _ u hu v hvImpl => by rw [mem_singleton.1 hu, mem_singleton.1 hvImpl]) (.inr p)).lamNeZero
    (inrInlNeZero a v₀ (c v₀) q h0 D)
  have hf : ∀ z, rationalInProof {.inl v₀} (.inr p) (famBox_2 a v₀ q c) (inrInl_37 a v₀ (c v₀) q D) z =
      inrInl_37 a v₀ (c v₀) q (insert p D) fun v => f v (z v) := by
    intro z
    rw [inrInlEqInr_2, hInrIdentity_5 (fun v => f v (z v)) (fun v => (z v).1) (fun _ => rfl)
      fun p' hp' => if_neg fun h : p' = p => hp (h ▸ hp')]
    simp only [rationalInProof, famBox_2, f, eq_self_iff_true, ↓reduceIte]
    exact if_congr ⟨fun h => (h _ (mem_singleton_self _)).symm,
      fun h u hu => by obtain rfl := mem_singleton.1 hu; exact h.symm⟩ rfl rfl
  have h2 := (polynomialGNonneg F.toTensorValuation (a.recGt v₀ (c v₀) q).y).sSupBound_2 f hf hR
    (ws := fun v x => (a.recGt v₀ (c v₀) q).wt v x.1) (wt := (a.recGt v₀ (c v₀) q).wt)
    (by rintro (v | _) x <;> exact le_rfl)
  rw [← disjSumEqInsert] at h1
  simp only [inrInlEqPolynomialGNonneg]
  linarith

theorem vleftBound_6 : a.zMod_7 F + (Vleft (Sum.elim a.y q) - Vleft a.y) * Real.log (Fintype.card M) ≤
    (a.recGt v₀ (c v₀) q).zMod_7 F := by
  have e1 : Vleft (Sum.elim a.y q) = Vleft (Sum.elim (fun v : (univ : Finset a.V) => a.y v) q) :=
    vleftIdentity_2 _ _ (by ext; simp [Sum.exists])
  have e2 : Vleft a.y = Vleft fun v : (univ : Finset a.V) => a.y v := vleftIdentity_2 _ _ (by ext; simp)
  rw [e1, e2, ← inrInlIdentity_2, ← vleftIdentity_10 a v₀ (c v₀) q univ]
  induction (univ : Finset Q) using Finset.induction_on with
  | empty => rw [inrInlIdentity_3 F a v₀ _ q h0, vleftIdentity_7]; simp
  | @insert p D hp ih => linarith [inrInlBound_7 F a v₀ q c ρ h0 hT hw hc D hp]
end

end ArithmeticProofFramework.FlatRealization.IteNeRightIffFlatTheory
