module
public import P.Framework.DyadicCycleBound.SumProductFormulas.PowersetSingle
public import P.Framework.DyadicCycleBound.SumProductFormulas.OffIdentity
public import P.Framework.DyadicCycleBound.SumProductFormulas.AddMonoidAlgebraLast

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.NormedAddCommGroupNormedSpace_2
open Finset hPowIdentity_7 Classical
open MulUnusedSectionVarsTheory (zMod)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne kIdentity powStrictBound injectiveInProof sumIdentity)
open Fintype (card)
noncomputable section
variable [Val]
variable {ι C R : Type} [Fintype C] {T r v w m D h₀ : ℕ} {H : ℕ → ℕ}

lemma expBoundIdentity_5 (hH : H r = H 0) (h0 : H 0 = h₀ * 2 ^ T + 1) (hw : 0 < w) (hm : 2 ^ T * (card C * m) < 2 ^ w)
    (hD : D ≤ m) (vr : C → Fin (r + 1)) {y : (ι → F) → C → Fin v → F} {ad : (ι → F) → Fin T → F}
    (hy : ∀ c i, CompCondition (y · c i)) (hd : ∀ i, CompCondition (ad · i)) :
    ∃ Θ : (zMod T → ι → F) → submoduleInProof_3, subalgebraInProof_7 (3000 * (card C * (v + 1) + (r + 1) * (T + r + 5) * (w + 1) + h₀)) Θ ∧
      ∀ x, (∀ g, ad (x g) = g) → (∀ g c, normedFieldEqNorm (y (x g) c) ≤ m) →
        Θ x = expBound H D vr fun g c => normedFieldEqNorm (y (x g) c) := by
  classical
  have : Nonempty (ι ⊕ Fin (r + 1) × Fin w) := ⟨.inr (0, ⟨0, hw⟩)⟩
  have hy' : ∀ c i, CompCondition fun z : ι ⊕ Fin (r + 1) × Fin w → F => y (fun i => z (.inl i)) c i :=
    fun c i => (hy c i).supportEqAlgebraMap _
  have ho : ∀ j k, CompCondition fun z : ι ⊕ Fin (r + 1) × Fin w → F => z (.inr (j, k)) := fun j k => Comp.CompCondition.existsArithmeticAbelianHeights _
  have hd' : ∀ i, CompCondition fun z : ι ⊕ Fin (r + 1) × Fin w → F => ad (fun i => z (.inl i)) i :=
    fun i => (hd i).supportEqAlgebraMap _
  have hB : card (zMod T) = 2 ^ T := by simp [zMod]
  have hoff : ∀ j, primrecGtRange vr (fun (_ : zMod T) _ => D) j ≤ 2 ^ T * (card C * m) := fun j => by
    simpa [hB] using cardBound_72 vr (n := fun (_ : zMod T) (_ : C) => D) (fun _ _ => hD) j
  obtain ⟨hOffIdentityLast, h3, e3Impl⟩ := offIdentity (T := T) (fun k => ho (Fin.last r) k) hd' h₀
    (off := primrecGtRange vr (fun (_ : zMod T) _ => D) (Fin.last r)) ((hoff _).trans_lt hm)
  have h1 := sumGt_14 (T := T) vr hy' ho
  have h2 := subalgebraInProof_81 (T := T) (submoduleGt fun j => submoduleGtOff (fun k => ho j k) (H 0)
    (primrecGtRange vr (fun (_ : zMod T) _ => D) j) (H j))
  refine ⟨_, submoduleArg (elimGt_2 (matrixIdentity_25 (matrixIdentity_25 h1 h2) h3)) ?_ fun _ => rfl, ?_⟩
  · simp only [Fintype.card_prod, Fintype.card_fin]
    have a1 : (r + 1) * (10 * w + 2) + (r + 1) * w ≤ 12 * ((r + 1) * (T + r + 5) * (w + 1)) := by
      have : w + 1 ≤ (T + r + 5) * (w + 1) := Nat.le_mul_of_pos_left _ (by omega)
      nlinarith
    have a2 : T + w + 1 ≤ (r + 1) * (T + r + 5) * (w + 1) := by
      have : T + w + 1 ≤ (T + r + 5) * (w + 1) := by nlinarith
      rw [mul_assoc]; exact this.trans (Nat.le_mul_of_pos_left _ (by omega))
    have a3 : (r + 1) * (T + (r + 1) + 4) = (r + 1) * (T + r + 5) := by ring
    rw [a3]
    nlinarith
  · intro x hx hxm
    set n : zMod T → C → ℕ := fun g c => normedFieldEqNorm (y (x g) c) with hn
    have hN : ∀ j, primrecGtRange vr n j < 2 ^ w := fun j => by
      have := cardBound_72 vr (n := n) (fun g c => hxm g c) j
      rw [hB] at this; omega
    let b0Impl : zMod T → Fin (r + 1) × Fin w → F := fun _ q => valuationLeOne w (primrecGtRange vr n q.1) q.2
    have hb0Impl : ∀ g j, normedFieldEqNorm (fun k => b0Impl g (j, k)) = primrecGtRange vr n j := fun g j => kIdentity (hN j)
    simp only [Sum.elim_inl, Sum.elim_inr]
    rw [Finset.sum_eq_single b0Impl (fun b _ hb => ?_) (by simp)]
    · rw [oneIdentity_2 (fun j g => by rw [hb0Impl g]; rfl), one_mul]
      by_cases hW : AddMonoidAlgebraCondition H D vr n
      · have hl := hW (Fin.last r)
        simp only [Fin.val_last, hH] at hl
        rw [oneIdentity_2 (fun g j => by rw [hb0Impl g]; exact hW j), one_mul,
          e3Impl _ (primrecGtRange vr n (Fin.last r)) (fun g => hx g) (fun g => hb0Impl g _) (by omega) (by rw [h0] at hl; omega)]
        simp [expBound, hW]
      · rw [valueEqZero_9 (fun h => hW fun j => by simpa [hb0Impl] using h 0 j), zero_mul]
        simp [expBound, hW]
    · rw [valueEqZero_9, zero_mul, zero_mul]
      intro hP
      apply hb
      funext g q
      exact congrFun (injectiveInProof ((hP q.1 g).trans (hb0Impl g q.1).symm)) q.2

structure SubmoduleMonoCondition (C R : Type) (r v m : ℕ) where
  var : C → Fin r
  sg : C → (R → F) → SignType
  nb : C → (R → F) → Fin v → F
  hSubmoduleGt_2 : ∀ c, SubmoduleValCondition 1 fun x => (sg c x : submoduleInProof_3)
  hInrGt : ∀ c k, SubmoduleValCondition 1 fun x : R ⊕ Unit → F => adjoinEqTop (x (.inr ()) = nb c (fun t => x (.inl t)) k)
  depLePow : ∀ c x, normedFieldEqNorm (nb c x) ≤ m

lemma submoduleEqArg (hH : H r = H 0) (h0 : H 0 = h₀ * 2 ^ T + 1) (hw : 0 < w) (hm : 2 ^ T * (card C * m) < 2 ^ w)
    (hD : D ≤ m) (K : SubmoduleMonoCondition C R (r + 1) v m) (arg : C → R → zMod T × ι) (ad : Fin T → ι) :
    ∃ Θ : (zMod T → ι → F) → submoduleInProof_3, subalgebraInProof_7 (3002 * (card C * (v + 1) + (r + 1) * (T + r + 5) * (w + 1) + h₀)) Θ ∧
      ∀ x, (∀ g i, x g (ad i) = g i) →
        Θ x = (((∏ g, ∏ c, (K.sg c fun t => x (g + (arg c t).1) (arg c t).2 : ℤ)) *
          expBound H D K.var fun g c => normedFieldEqNorm (K.nb c fun t => x (g + (arg c t).1) (arg c t).2) : ℤ) : submoduleInProof_3) := by
  classical
  have hy : ∀ c i, CompCondition fun z : ι ⊕ C × Fin v → F => z (.inr (c, i)) := fun c i => Comp.CompCondition.existsArithmeticAbelianHeights _
  have hd : ∀ i, CompCondition fun z : ι ⊕ C × Fin v → F => z (.inl (ad i)) := fun i => Comp.CompCondition.existsArithmeticAbelianHeights _
  obtain ⟨hVar, hHcase, em⟩ := expBoundIdentity_5 (T := T) (ι := ι ⊕ C × Fin v) hH h0 hw hm hD K.var
    (y := fun z c i => z (.inr (c, i))) (ad := fun z i => z (.inl (ad i))) hy hd
  have hc : submoduleInProof_14 (card C * (card (Fin v) * 1)) fun q : zMod T × (ι ⊕ C × Fin v) → F =>
      adjoinEqTop (∀ c k, q (0, .inr (c, k)) = K.nb c (fun t => q ((arg c t).1, .inl (arg c t).2)) k) :=
    submoduleGt fun c => submoduleGt fun k => submoduleInProof_40 (submoduleGt_5 (submoduleInProof_14.lift (K.hInrGt c k))
      (Sum.elim (fun t => ((arg c t).1, Sum.inl (arg c t).2)) fun _ => (0, Sum.inr (c, k)))) fun q => rfl
  have hs : submoduleInProof_14 (card C * 1) fun q : zMod T × ι → F => ∏ c, ((K.sg c fun t => q (arg c t) : SignType) : submoduleInProof_3) :=
    submoduleGtProd fun c => submoduleGt_5 (submoduleInProof_14.lift (K.hSubmoduleGt_2 c)) (arg c)
  refine ⟨_, submoduleArg (matrixIdentity_25 (prodGt_3 hs) (elimGt_2 (matrixIdentity_25 (addGt_33 hc) hHcase))) ?_ fun _ => rfl, ?_⟩
  · simp only [Fintype.card_prod, Fintype.card_fin, mul_one]
    generalize (r + 1) * (T + r + 5) * (w + 1) = X
    generalize card C = a
    ring_nf; omega
  · intro x hx
    let b0Impl : zMod T → C × Fin v → F := fun g q => K.nb q.1 (fun t => x (g + (arg q.1 t).1) (arg q.1 t).2) q.2
    simp only [Sum.elim_inl, Sum.elim_inr, add_zero]
    rw [Finset.sum_eq_single b0Impl (fun b _ hb => ?_) (by simp)]
    · rw [oneIdentity_2 (fun g c k => rfl), one_mul, em _ (fun g => funext fun i => hx g i)
        (fun g c => K.depLePow c fun t => x (g + (arg c t).1) (arg c t).2)]
      push_cast
      rfl
    · rw [valueEqZero_9, zero_mul]
      intro hP
      exact hb (funext fun g => funext fun q => hP g q.1 q.2)

omit [Val] [Fintype C] in
def SubmoduleMonoCondition.comapSubmodule {C' : Type} (K : SubmoduleMonoCondition C R r v m) (f : C' → C) : SubmoduleMonoCondition C' R r v m :=
  ⟨fun c => K.var (f c), fun c => K.sg (f c), fun c => K.nb (f c), fun _ => K.hSubmoduleGt_2 _, fun _ => K.hInrGt _,
    fun _ => K.depLePow _⟩

omit [Val] in
theorem valEqFinsupp_2 {V : Val} {s α : ℕ} {I : Type} {Φ : I → (zMod T → ι → F) → submoduleInProof_3} (hH : H r = H 0)
    (h0 : H 0 = h₀ * 2 ^ T + 1) (hw : 0 < w) (hm : 2 ^ T * (s * m) < 2 ^ w) (hD : D ≤ m)
    (K : SubmoduleMonoCondition (@MatrixOverCondition V) (@NumberFieldFinrankCondition_4 V) (r + 1) v m) (hK : ∀ f x, @MatrixOverCondition.ev V f x =
      AddMonoidAlgebra.single (Finsupp.single (K.var f : ℕ) ((normedFieldEqNorm (K.nb f x) : ℤ) - D)) (K.sg f x : ℤ))
    (h : @StarCastGtCondition V _ _ _ s α Φ) : ∃ Ψ : I → (zMod T → ι → F) → ℤ,
      @StarCastGtCondition Val.aevalEqZero_2 _ _ _ (3003 * (s * (v + 1) + (r + 1) * (T + r + 5) * (w + 1) + h₀)) (α + T)
        (fun i x => (Ψ i x : submoduleInProof_3)) ∧
      ∀ i x, (Ψ i x : ℚ) = 2 ^ H 0 * comapBoundZeroLeOneLe H (r + 1) (normEqCastGt (Finsupp.single 0 (H 0)) * Φ i x) := by
  classical
  obtain ⟨E, _, Θ, d, hE, ⟨A, addSubgroupLam, _, _, arg, rel, hA, shortInProof_3, hΘ⟩, hd⟩ := h
  have hmC : 2 ^ T * (card addSubgroupLam * m) < 2 ^ w :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ shortInProof_3)) hm
  obtain ⟨hEtaleLamVal, hPowIdentity_42, etaleLam⟩ := @submoduleEqArg Val.aevalEqZero_2 (((E ⊕ Fin T) ⊕ ι) ⊕ A) addSubgroupLam (@NumberFieldFinrankCondition_4 V) _ T r v w m D h₀ H hH h0 hw hmC hD
    (K.comapSubmodule rel) (fun c t => ((arg c t).1, Sum.elim (Sum.elim (fun a => .inl (.inl (.inl a)))
      fun j => .inl (.inr j)) .inr (arg c t).2)) (fun j => .inl (.inl (.inr j)))
  refine ⟨fun i x => ∑ u : zMod T → A → F, (∏ g, ∏ c, (K.sg (rel c) fun t =>
      Sum.elim (Sum.elim (d i (g + (arg c t).1)) (x (g + (arg c t).1))) (u (g + (arg c t).1)) (arg c t).2 : ℤ)) *
      expBound H D (fun c => K.var (rel c)) fun g c => normedFieldEqNorm (K.nb (rel c) fun t =>
      Sum.elim (Sum.elim (d i (g + (arg c t).1)) (x (g + (arg c t).1))) (u (g + (arg c t).1)) (arg c t).2),
    ⟨E ⊕ Fin T, inferInstance, fun z => ∑ u : zMod T → A → F, hEtaleLamVal fun g => Sum.elim (z g) (u g),
      fun i g => Sum.elim (d i g) g, ?_, @submoduleArg Val.aevalEqZero_2 _ _ _ _ _ _ (@elimGt_2 Val.aevalEqZero_2 _ _ _ A _ _ hPowIdentity_42) ?_
      fun _ => rfl, ?_⟩, ?_⟩
  · simp only [Fintype.card_sum, Fintype.card_fin]; omega
  · have := Nat.mul_le_mul_right (v + 1) shortInProof_3
    have : s ≤ s * (v + 1) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  · intro i x
    have key : ∀ g u (p : (E ⊕ ι) ⊕ A), Sum.elim (Sum.elim (Sum.elim (d i g) g) (x g)) u
        (Sum.elim (Sum.elim (fun a => .inl (.inl (.inl a))) fun j => .inl (.inr j)) .inr p) =
        Sum.elim (Sum.elim (d i g) (x g)) u p := by
      rintro g u ((a | a) | a) <;> rfl
    push_cast
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [etaleLam _ fun g j => rfl]
    simp only [key, SubmoduleMonoCondition.comapSubmodule]
    push_cast
    rfl
  · intro i x
    rw [← hd i x, hΘ]
    simp only [hK]
    rw [Finset.mul_sum, comapBoundZeroLeOneLe, coeffSumIdentity, Finset.mul_sum]
    push_cast
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← comapBoundZeroLeOneLe, finsuppEqExpBound hH (fun c => K.var (rel c))]
    push_cast
    rfl

end
end ArithmeticProofFramework.DyadicCycleBound.NormedAddCommGroupNormedSpace_2
