module
public import P.EffectiveHeightBounds.PrimrecPolynomials.OthersZip

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

namespace NatSumNatEquivNatOfNatEncodeTheory

open MvPolynomial

def recMotive_4 {β : Type} (L : List β) (k : ℕ) : List (List β) :=
  Nat.rec (motive := fun _ => List (List β)) [[]]
    (fun _ acc => L.flatMap fun a => acc.map (List.cons a)) k

theorem lMemRecMotive {β : Type} (L : List β) :
    ∀ l : List β, (∀ x ∈ l, x ∈ L) → l ∈ recMotive_4 L l.length
  | [], _ => by simp [recMotive_4]
  | a :: l, h => by
    change a :: l ∈ L.flatMap fun b => (recMotive_4 L l.length).map (List.cons b)
    exact List.mem_flatMap.2 ⟨a, h a (by simp), List.mem_map.2
      ⟨l, lMemRecMotive L l (fun x hx => h x (by simp [hx])), rfl⟩⟩

theorem primrecRecMotive {β : Type} [Primcodable β] :
    Primrec₂ (recMotive_4 : List β → ℕ → List (List β)) :=
  Primrec.nat_rec' (f := fun p : List β × ℕ => p.2) (g := fun _ => ([[]] : List (List β)))
    (h := fun p q => p.1.flatMap fun a => q.2.map (List.cons a)) Primrec.snd (Primrec.const _)
    (Primrec.list_flatMap (Primrec.fst.comp Primrec.fst)
      (Primrec.list_map (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
        (Primrec.list_cons.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂).to₂)

def subringInProof_83 (s : ℕ) : List ℤ := (List.range (2 * s + 1)).map (Denumerable.ofNat ℤ)

theorem primrecSubring : Primrec subringInProof_83 :=
  Primrec.list_map (Primrec.list_range.comp
      (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id)))
    ((Primrec.ofNat ℤ).comp Primrec.snd).to₂

theorem encodableLtAdd {s : ℕ} {a : ℤ} (h : |a| ≤ s) : Encodable.encode a < 2 * s + 1 := by
  have he : ∀ b : ℤ, Encodable.encode b = Equiv.natSumNatEquivNat (Equiv.intEquivNatSumNat b) :=
    fun _ => rfl
  rw [he]
  rcases a with n | n
  · simp only [Equiv.intEquivNatSumNat, Equiv.coe_fn_mk, Equiv.natSumNatEquivNat_apply,
      Sum.elim_inl]
    have : (n : ℤ) ≤ s := by simpa using h
    omega
  · simp only [Equiv.intEquivNatSumNat, Equiv.coe_fn_mk, Equiv.natSumNatEquivNat_apply,
      Sum.elim_inr]
    have h2 : |Int.negSucc n| = (n : ℤ) + 1 := by
      rw [Int.negSucc_eq, abs_neg, abs_of_nonneg (by positivity)]
    have : (n : ℤ) + 1 ≤ s := h2 ▸ h
    omega

theorem aMemSubring_5 {s : ℕ} {a : ℤ} (h : |a| ≤ s) : a ∈ subringInProof_83 s :=
  List.mem_map.2
    ⟨Encodable.encode a, List.mem_range.2 (encodableLtAdd h), Denumerable.ofNat_encode a⟩

def recMotiveRange (n s : ℕ) : List (List ℕ) := recMotive_4 (List.range (s + 1)) n

def flatMapSubring (n s : ℕ) : List (List ℕ × ℤ) :=
  (recMotiveRange n s).flatMap fun e => (subringInProof_83 s).map fun a => (e, a)

def rangeFlatMap_2 (n s : ℕ) : List othersInProof_2 :=
  (List.range ((recMotiveRange n s).length + 1)).flatMap (recMotive_4 (flatMapSubring n s))

def rangeFlatMap (s : ℕ) : List (ℕ × List othersInProof_2) :=
  (List.range (s + 1)).flatMap fun n =>
    ((List.range (s + 1)).flatMap (recMotive_4 (rangeFlatMap_2 n s))).map fun l => (n, l)

theorem primrecInProof_65 : Primrec₂ recMotiveRange :=
  primrecRecMotive.comp (Primrec.list_range.comp (Primrec.succ.comp Primrec.snd)) Primrec.fst

theorem primrecInProof_40 : Primrec₂ flatMapSubring :=
  Primrec.list_flatMap primrecInProof_65
    (Primrec.list_map (primrecSubring.comp (Primrec.snd.comp Primrec.fst))
      (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂).to₂

theorem primrecInProof_59 : Primrec₂ rangeFlatMap_2 :=
  Primrec.list_flatMap
    (Primrec.list_range.comp (Primrec.succ.comp (Primrec.list_length.comp primrecInProof_65)))
    (primrecRecMotive.comp (primrecInProof_40.comp (Primrec.fst.comp Primrec.fst)
      (Primrec.snd.comp Primrec.fst)) Primrec.snd).to₂

theorem primrecInProof_20 : Primrec rangeFlatMap :=
  Primrec.list_flatMap (Primrec.list_range.comp Primrec.succ)
    (Primrec.list_map
      (Primrec.list_flatMap (Primrec.list_range.comp (Primrec.succ.comp Primrec.fst))
        (primrecRecMotive.comp
          (primrecInProof_59.comp (Primrec.snd.comp Primrec.fst) (Primrec.fst.comp Primrec.fst))
          Primrec.snd).to₂)
      (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂).to₂

def supportToList_3 {n : ℕ} (p : MvPolynomial (Fin n) ℤ) : othersInProof_2 :=
  p.support.toList.map fun d : Fin n →₀ ℕ => (List.ofFn (d : Fin n → ℕ), p.coeff d)

theorem aevalIdentityEqP_3 {n : ℕ} (p : MvPolynomial (Fin n) ℤ) :
    (supportToList_3 p).aevalIdentity_20 n = p := by
  have htermImpl : ∀ d : Fin n →₀ ℕ, C (p.coeff d) * ∏ i : Fin n, X i ^ (List.ofFn d).getD i 0 =
      monomial d (p.coeff d) := by
    intro d
    rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    simp [List.getD_eq_getElem?_getD]
  unfold othersInProof_2.aevalIdentity_20 supportToList_3
  rw [List.map_map]
  simp only [Function.comp_def, htermImpl]
  rw [Finset.sum_map_toList, support_sum_monomial_coeff]

theorem supportOfFnMem {n s : ℕ} (p : MvPolynomial (Fin n) ℤ)
    (h : ∀ d ∈ p.support, (∀ i, d i ≤ s) ∧ |p.coeff d| ≤ s) : supportToList_3 p ∈ rangeFlatMap_2 n s := by
  classical
  have hexpImpl : ∀ d ∈ p.support, List.ofFn (d : Fin n → ℕ) ∈ recMotiveRange n s := by
    intro d hd
    have := lMemRecMotive (List.range (s + 1)) (List.ofFn (d : Fin n → ℕ)) (by
      intro x hx
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
      exact List.mem_range.2 (Nat.lt_succ_of_le ((h d hd).1 i)))
    simpa [recMotiveRange] using this
  have hcard : p.support.card ≤ (recMotiveRange n s).length := by
    calc p.support.card = (p.support.image fun d : Fin n →₀ ℕ => List.ofFn (d : Fin n → ℕ)).card :=
          (Finset.card_image_of_injective _ fun a b hab =>
            DFunLike.coe_injective (List.ofFn_injective hab)).symm
      _ ≤ (recMotiveRange n s).toFinset.card :=
          Finset.card_le_card fun x hx => by
            obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hx
            exact List.mem_toFinset.2 (hexpImpl d hd)
      _ ≤ _ := List.toFinset_card_le _
  refine List.mem_flatMap.2 ⟨(supportToList_3 p).length, ?_, lMemRecMotive _ _ ?_⟩
  · simpa [supportToList_3, Nat.lt_succ_iff] using hcard
  · intro x hx
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hx
    have hd' := Finset.mem_toList.1 hd
    exact List.mem_flatMap.2 ⟨_, hexpImpl d hd', List.mem_map.2 ⟨_, aMemSubring_5 (h d hd').2, rfl⟩⟩

theorem memFlatMapMemRangeMem {s n : ℕ} {l : List othersInProof_2} (hn : n ≤ s) (hl : l.length ≤ s)
    (h : ∀ c ∈ l, c ∈ rangeFlatMap_2 n s) : (n, l) ∈ rangeFlatMap s :=
  List.mem_flatMap.2 ⟨n, List.mem_range.2 (Nat.lt_succ_of_le hn), List.mem_map.2
    ⟨l, List.mem_flatMap.2 ⟨l.length, List.mem_range.2 (Nat.lt_succ_of_le hl),
      lMemRecMotive _ l h⟩, rfl⟩⟩

end NatSumNatEquivNatOfNatEncodeTheory

end Arithmetic.AbelianHeights
