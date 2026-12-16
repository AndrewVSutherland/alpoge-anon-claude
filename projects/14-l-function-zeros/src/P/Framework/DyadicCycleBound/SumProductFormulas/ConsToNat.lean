module
public import P.Framework.DyadicCycleBound.SumProductFormulas.StarCastGtConditionMono

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound
open Finset hPowIdentity_7 Classical
open MulUnusedSectionVarsTheory (zMod)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne kIdentity powStrictBound injectiveInProof sumIdentity)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
variable {ι : Type} {s b T : ℕ}

def encInProof (s b : ℕ) : ℕ := 24000 * (s + 2 ^ b) * (b + 1) ^ 3

lemma mulLeCard_2 (J : Type) [Fintype J] {m : ℕ} (hm : 0 < m) :
    ∃ (n : ℕ) (grp : J → Fin n), n * m ≤ card J + m ∧ ∀ i, card {j // grp j = i} ≤ m := by
  let e := Fintype.equivFin J
  refine ⟨card J / m + 1, fun j => ⟨(e j : ℕ) / m, Nat.lt_succ_of_le (Nat.div_le_div_right (e j).2.le)⟩,
    ?_, fun i => ?_⟩
  · rw [add_mul, one_mul]; exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _
  refine (Fintype.card_le_of_injective (fun j => (⟨(e j.1 : ℕ) % m, Nat.mod_lt _ hm⟩ : Fin m)) ?_).trans
    (Fintype.card_fin m).le
  rintro ⟨j, hj⟩ ⟨k, hk⟩ h
  have h1 : (e j : ℕ) / m = (e k : ℕ) / m := by simpa using congrArg Fin.val (hj.trans hk.symm)
  have h2 : (e j : ℕ) % m = (e k : ℕ) % m := by simpa using congrArg Fin.val h
  exact Subtype.ext (e.injective (Fin.ext (by
    rw [← Nat.div_add_mod (e j : ℕ) m, ← Nat.div_add_mod (e k : ℕ) m, h1, h2])))

lemma submoduleGt_56 [Val] [Nonempty ι] {J K1 K2 : Type} [Fintype J] [Fintype K1] [Fintype K2] (hJImpl : card J ≤ s)
    (h1 : card K1 = b) (h2 : card K2 = b + 2) {a : (ι → F) → J → K1 → F} {o : (ι → F) → J → K2 → F}
    (G : (K1 → F) → K2 → F) (ha : ∀ j k, CompCondition (a · j k)) (ho : ∀ j k, CompCondition (o · j k)) :
    submoduleInProof_14 (encInProof s b) fun x => adjoinEqTop (∀ j, o x j = G (a x j)) := by
  obtain ⟨n, grp, hn, hg⟩ := mulLeCard_2 J (m := 2 ^ b) (by positivity)
  have hi : ∀ i : Fin n, submoduleInProof_14 (1000 * 2 ^ (b + 1) * (b + (b + 2) + 1) * (b + 1 + 1) ^ 2)
      fun x => adjoinEqTop (∀ j : {j // grp j = i}, o x j = G (a x j)) := fun i => by
    have hσ : card {j // grp j = i} + 2 ^ card K1 ≤ 2 ^ (b + 1) := by
      rw [h1, pow_succ]; have := hg i; omega
    refine submoduleInProof_27 (submoduleGt_19 hσ (a := fun x j => a x j) (o := fun x j => o x j) (g := fun _ => G)
      (fun j k => ha j k) (fun j k => ho j k)
      fun j k => ⟨Classical.arbitrary ι, fun _ => G j k, fun _ => rfl⟩) ?_
    rw [h1, h2]; gcongr; rw [pow_succ]; have := hg i; omega
  refine submoduleInProof_14.mono (submoduleGt hi) ?_ fun x => ?_
  · have e1 : n * 2 ^ (b + 1) ≤ 2 * (s + 2 ^ b) := by rw [pow_succ]; nlinarith
    have e2 : (b + (b + 2) + 1) * (b + 1 + 1) ^ 2 ≤ 12 * (b + 1) ^ 3 := by
      nlinarith [Nat.zero_le (b ^ 3), Nat.zero_le (b ^ 2), Nat.zero_le b]
    calc Fintype.card (Fin n) * (1000 * 2 ^ (b + 1) * (b + (b + 2) + 1) * (b + 1 + 1) ^ 2)
        = 1000 * (n * 2 ^ (b + 1)) * ((b + (b + 2) + 1) * (b + 1 + 1) ^ 2) := by
          rw [Fintype.card_fin]; ring
      _ ≤ 1000 * (2 * (s + 2 ^ b)) * (12 * (b + 1) ^ 3) := by gcongr
      _ = encInProof s b := by unfold encInProof; ring
  · congr 1; exact propext ⟨fun h j => h _ ⟨j, rfl⟩, fun h i j => h j⟩

structure Val.ProdCoeSortCondition_2 (W V : Val) {K : Type} (dec : (K → F) → SignType × ℤ) (enc : SignType × ℤ → K → F) : Prop where
  hasImpl : ∀ t, W.SrcCompatAevalIffTgtData (V.var t) dec
  encodeEqL : ∀ t v, dec (enc (V.φ t v)) = V.φ t v

section
variable {V W : Val} {K N : Type} {dec : (K → F) → SignType × ℤ} {enc : SignType × ℤ → K → F}

def elimInr_57 (nm : V.matrixInProof_55 → N → F) (f : @MatrixOverCondition V) (v : @NumberFieldFinrankCondition_4 V → F) : N ⊕ Fin V.a → F :=
  f.elim (fun _ => 0) fun c => Sum.elim (nm c.1) fun k => c.2.2 k (v (.inr k))

def encInvFun [Nonempty V.matrixInProof_55] (nm : V.matrixInProof_55 → N → F) (enc : SignType × ℤ → K → F) (tag : N ⊕ Fin V.a → F) : K → F :=
  enc (V.φ (Function.invFun nm fun k => tag (.inl k)) fun k => tag (.inr k))

def submoduleInProof_515 (dec : (K → F) → SignType × ℤ) (f : @MatrixOverCondition V) (v : @NumberFieldFinrankCondition_4 V → F) (o : K → F) : submoduleInProof_3 :=
  f.elim (fun s => (s fun t => v (.inl t) : SignType)) fun c =>
    if c.2.1 (v (.inl 0)) = 1 then mono (V.var c.1) (dec o) else 1

lemma submoduleIdentity_157 [Nonempty V.matrixInProof_55] (h : W.ProdCoeSortCondition_2 V dec enc) {nm : V.matrixInProof_55 → N → F} (hn : nm.Injective)
    (f : @MatrixOverCondition V) (v : @NumberFieldFinrankCondition_4 V → F) : submoduleInProof_515 dec f v (encInvFun nm enc (elimInr_57 nm f v)) = @MatrixOverCondition.ev V f v := by
  rcases f with s | c
  · rfl
  · simp only [submoduleInProof_515, encInvFun, elimInr_57, MatrixOverCondition.ev, Sum.elim_inr, Sum.elim_inl]
    rw [Function.leftInverse_invFun hn c.1, h.encodeEqL]

lemma elimInrGt_2 [Nonempty ι] (nm : V.matrixInProof_55 → N → F) (f : @MatrixOverCondition V) (arg : @NumberFieldFinrankCondition_4 V → ι) (k) :
    CompCondition fun x : ι → F => elimInr_57 nm f (fun t => x (arg t)) k := by
  rcases f with s | c
  · exact ⟨Classical.arbitrary ι, fun _ => 0, fun _ => rfl⟩
  rcases k with n | k
  · exact ⟨Classical.arbitrary ι, fun _ => nm c.1 n, fun _ => rfl⟩
  · exact ⟨arg (.inr k), c.2.2 k, fun _ => rfl⟩

lemma submoduleGt_78 (h : W.ProdCoeSortCondition_2 V dec enc) (f : @MatrixOverCondition V) (arg : @NumberFieldFinrankCondition_4 V → ι) (o : K → ι) :
    @submoduleInProof_14 W ι 10 fun x => submoduleInProof_515 dec f (fun t => x (arg t)) fun k => x (o k) := by
  let _ : Val := W
  have : Nonempty ι := ⟨arg (.inl 0)⟩
  have hl : ∀ t, CompCondition fun x : ι → F => x (arg t) := fun t => ⟨arg t, id, fun _ => rfl⟩
  rcases f with s | c
  · refine submoduleInProof_27 (submoduleInProof_40 (submoduleInProof_14.val (hl (.inl 0)) (hl (.inl 1)) (hl (.inl 2))
      (fun a b c => ((s ![a, b, c] : SignType) : submoduleInProof_3)) fun a b c => ⟨_, rfl⟩) fun x => ?_) (by norm_num)
    simp only [submoduleInProof_515, Sum.elim_inl]
    congr 2; funext t; fin_cases t <;> rfl
  · exact actOutMatrix ι 1 _ _ ⟨arg (.inl 0), c.2.1, fun _ => rfl⟩
      (submoduleInProof_14.matrixEqAeval (h.hasImpl c.1) (g := fun x k => x (o k)) fun k => ⟨o k, id, fun _ => rfl⟩)

lemma submoduleGtRel [Fintype K] [Fintype N] [Nonempty V.matrixInProof_55] (h : W.ProdCoeSortCondition_2 V dec enc) {nm : V.matrixInProof_55 → N → F}
    (hn : nm.Injective) (h1 : card N + V.a = b) (h2 : card K = b + 2) {C : Type} [Fintype C] (hC : card C ≤ s)
    (arg : C → @NumberFieldFinrankCondition_4 V → ι) (rel : C → @MatrixOverCondition V) :
    @submoduleInProof_14 W ι (s * (b + 12) + encInProof s b) fun x => ∏ c, @MatrixOverCondition.ev V (rel c) fun t => x (arg c t) := by
  let _ : Val := W
  rcases isEmpty_or_nonempty C with hC0Impl | ⟨⟨c0⟩⟩
  · exact submoduleInProof_40 oneGt fun x => by simp
  have : Nonempty ι := ⟨arg c0 (.inl 0)⟩
  have hL := submoduleGt_56 (ι := ι ⊕ C × K) (J := C) (K1 := N ⊕ Fin V.a) (K2 := K) hC
    (by rw [Fintype.card_sum, Fintype.card_fin, h1]) h2
    (a := fun y c k => elimInr_57 nm (rel c) (fun t => y (.inl (arg c t))) k) (o := fun y c k => y (.inr (c, k)))
    (encInvFun nm enc) (fun c k => elimInrGt_2 nm (rel c) (fun t => Sum.inl (arg c t)) k)
    fun c k => ⟨.inr (c, k), id, fun _ => rfl⟩
  have hP := submoduleCard (B := C × K) (submoduleInProof_14.prodMemCard (J := Option C) (s := fun j => Option.elim j (encInProof s b) fun _ => 10)
    (Φ := fun j y => Option.elim j (adjoinEqTop (∀ c, (fun k => y (.inr (c, k))) =
        encInvFun nm enc fun k => elimInr_57 nm (rel c) (fun t => y (.inl (arg c t))) k))
      fun c => submoduleInProof_515 dec (rel c) (fun t => y (.inl (arg c t))) fun k => y (.inr (c, k)))
    fun j => by
      cases j with
      | none => exact hL
      | some c => exact submoduleGt_78 h (rel c) (fun t => Sum.inl (arg c t)) fun k => Sum.inr (c, k))
  refine submoduleInProof_14.mono hP ?_ fun x => ?_
  · simp only [Fintype.sum_option, Option.elim, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      Fintype.card_prod, h2]
    nlinarith
  · let y0Impl : C × K → F := fun p => encInvFun nm enc (elimInr_57 nm (rel p.1) fun t => x (arg p.1 t)) p.2
    simp only [Fintype.prod_option, Option.elim, Sum.elim_inl, Sum.elim_inr]
    calc _ = ∑ y : C × K → F, adjoinEqTop (y = y0Impl) *
          ∏ c, submoduleInProof_515 dec (rel c) (fun t => x (arg c t)) fun k => y (c, k) := by
          refine Finset.sum_congr rfl fun y _ => ?_
          congr 1; apply propextExactsEq; constructor
          · intro hy; funext ⟨c, k⟩; exact congrFun (hy c) k
          · rintro rfl c; rfl
      _ = _ := by rw [sumIdentity_4]; exact Finset.prod_congr rfl fun c _ => submoduleIdentity_157 h hn _ _

lemma argRel_2 [Fintype K] [Fintype N] [Nonempty V.matrixInProof_55] (h : W.ProdCoeSortCondition_2 V dec enc) {nm : V.matrixInProof_55 → N → F}
    (hn : nm.Injective) (h1 : card N + V.a = b) (h2 : card K = b + 2) {Θ : (zMod T → ι → F) → submoduleInProof_3}
    (H : @subalgebraInProof_7 V _ _ s Θ) : @subalgebraInProof_7 W _ _ (s * (b + 13) + encInProof s b) Θ := by
  let _ : Val := W
  obtain ⟨A, addSubgroupLam, _, _, arg, rel, hA, shortInProof_3, hΘ⟩ := H
  exact submoduleArg (elimGt_2 (B := A) (prodGt_3 (submoduleGtRel h hn h1 h2 shortInProof_3 arg rel))) (by nlinarith) hΘ

lemma pairwiseGtDisjoint [Nonempty V.matrixInProof_55] (h : card V.matrixInProof_55 * 2 ^ V.a ≤ 2 ^ b) :
    V.a ≤ b ∧ ∃ nm : V.matrixInProof_55 → Fin (b - V.a) → F, nm.Injective := by
  have ha : V.a ≤ b := (Nat.pow_le_pow_iff_right (by norm_num)).mp
    ((Nat.le_mul_of_pos_left _ Fintype.card_pos).trans h)
  refine ⟨ha, ?_⟩
  have hc : card V.matrixInProof_55 ≤ card (Fin (b - V.a) → F) := by
    rw [show 2 ^ b = 2 ^ (b - V.a) * 2 ^ V.a by rw [← pow_add, Nat.sub_add_cancel ha]] at h
    simpa [Fintype.card_fun] using Nat.le_of_mul_le_mul_right h (by positivity)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
  exact ⟨e, e.injective⟩

theorem StarCastGtCondition.sizeLeSelfPow [Fintype K] (h : W.ProdCoeSortCondition_2 V dec enc) (h1 : card V.matrixInProof_55 * 2 ^ V.a ≤ 2 ^ b)
    (h2 : card K = b + 2) {α : ℕ} {I : Type} {Φ : I → (zMod T → ι → F) → submoduleInProof_3} (H : @StarCastGtCondition V _ _ _ s α Φ) :
    @StarCastGtCondition W _ _ _ (10 ^ 5 * (s + 2 ^ b) * (b + 1) ^ 3) α Φ := by
  let _ : Val := W
  obtain ⟨D, _, Θ, d, hD, H', hΦ⟩ := H
  refine ⟨D, ‹_›, Θ, d, hD, ?_, hΦ⟩
  rcases isEmpty_or_nonempty V.matrixInProof_55 with hT | hT
  · refine submoduleArg (subalgebraInProof_7.lift' (V := V) (V' := W) (fun t => isEmptyElim t) H') ?_ fun _ => rfl
    have : s ≤ (s + 2 ^ b) * (b + 1) ^ 3 := (Nat.le_add_right s _).trans (Nat.le_mul_of_pos_right _ (by positivity))
    rw [mul_assoc]; exact this.trans (Nat.le_mul_of_pos_left _ (by norm_num))
  obtain ⟨ha, nm, hn⟩ := pairwiseGtDisjoint h1
  refine submoduleArg (argRel_2 h hn (by rw [Fintype.card_fin, Nat.sub_add_cancel ha]) h2 H') ?_ fun _ => rfl
  have e1 : b + 1 ≤ (b + 1) ^ 3 := Nat.le_self_pow (by norm_num) _
  have e2 : s * (b + 13) ≤ (s + 2 ^ b) * (13 * (b + 1) ^ 3) := Nat.mul_le_mul (by omega) (by omega)
  calc s * (b + 13) + encInProof s b ≤ (s + 2 ^ b) * (13 * (b + 1) ^ 3) + encInProof s b := by gcongr
    _ = 24013 * ((s + 2 ^ b) * (b + 1) ^ 3) := by unfold encInProof; ring
    _ ≤ 10 ^ 5 * ((s + 2 ^ b) * (b + 1) ^ 3) := by gcongr; norm_num
    _ = _ := by ring
end

def consToNat (b D : ℕ) (p : SignType × ℤ) : Fin (b + 2) → F :=
  Fin.cons (if p.1 = 0 then 0 else 1) (Fin.cons (if p.1 = 1 then 0 else 1) (valuationLeOne b (p.2 + D).toNat))

lemma signTypeEqP {D : ℕ} (hD : 2 * D < 2 ^ b) {p : SignType × ℤ} (hp : |p.2| ≤ D) :
    ((if consToNat b D p 0 = 0 then 0 else if consToNat b D p 1 = 0 then 1 else -1 : SignType),
      (normedFieldEqNorm (fun k : Fin b => consToNat b D p k.succ.succ) : ℤ) - D) = p := by
  obtain ⟨σ, h⟩ := p
  have hk : (fun k : Fin b => consToNat b D (σ, h) k.succ.succ) = valuationLeOne b (h + D).toNat := by
    funext k; simp [consToNat]
  have h1 := abs_le.mp hp
  have hlt : (h + D).toNat < 2 ^ b := by omega
  rw [hk, kIdentity hlt]
  refine Prod.ext ?_ ?_
  · cases σ <;> simp [consToNat]
  · simp only; omega

end
end ArithmeticProofFramework.DyadicCycleBound
