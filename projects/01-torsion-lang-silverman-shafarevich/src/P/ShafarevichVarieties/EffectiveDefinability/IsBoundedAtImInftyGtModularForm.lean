import P.ShafarevichVarieties.EffectiveDefinability.AckBound
import P.ShafarevichVarieties.EffectiveDefinability.Subst
import P.ShafarevichVarieties.EffectiveDefinability.Top

set_option autoImplicit false
namespace EffectiveDefinability.PrimrecEncTheory
open EffectiveDefinability.subalgebraInProof_5 EffectiveDefinability.subalgebraInProof_5.subalgebraEnd_2

theorem encodableLeTop (b : ℕ) : ∀ l : List ℤ, (∀ x ∈ l, cd x < b) → Encodable.encode l ≤ PrimrecEncTheory.top b l.length
  | [], _ => le_rfl
  | x :: l, h => by
    rw [Encodable.encode_list_cons, List.length_cons, PrimrecEncTheory.top, Function.iterate_succ_apply']
    exact Nat.succ_le_succ (pairStrictBound (h x List.mem_cons_self) (encodableLeTop b l fun y m => h y (List.mem_cons_of_mem _ m))).le
theorem sumLeCard {Γ : EncArrTopEncData} {N : Γ.α → ℕ} (hN : PrimrecPredEncCondition Γ N) (P : Γ.α → ℕ → Prop) (h : MatrixPderivGtNotAndCases (Γ.ixImpl fun _ => ℕ) fun z => P z.1 z.2) : MatrixPderivGtNotAndCases Γ fun a => ∃ n ≤ N a, P a n := by
  obtain ⟨g, hg, e⟩ := hN
  obtain ⟨R, r, q⟩ := h
  refine ⟨_, Γ.L.not _ (Γ.L.logHeightBound _ _ (Γ.L.not _ r) (Primrec.succ.comp hg)), fun a => ⟨fun ⟨n, l, p⟩ H => H n (Nat.lt_succ_of_le (l.trans_eq (e a))) ((q ⟨a, n⟩).1 p),
    fun H => not_not.1 fun c => H fun n l p => c ⟨n, (Nat.le_of_lt_succ l).trans_eq (e a).symm, (q ⟨a, n⟩).2 p⟩⟩⟩

theorem isBoundedAtImInftyGtModularForm : EffectiveDefinability.subalgebraInProof_5.NatAbsCondition_2 := by
  intro Γ ι _ _ T N hN
  refine ⟨sumLeCard hN, fun P h => ?_⟩
  obtain ⟨b, m, hb, hm, H⟩ := T
  obtain ⟨g, hg, e⟩ := hN
  have u1 : ∀ x y : ℕ, (x.pair y).unpair.1 = x := fun x y => congrArg Prod.fst (Nat.unpair_pair x y)
  have primrecGtUnpair : ∀ x y : ℕ, (x.pair y).unpair.2 = y := fun x y => congrArg Prod.snd (Nat.unpair_pair x y)
  have hXEqPair : ∀ x y z : ℕ, x = ((x.pair y).pair z).unpair.1.unpair.1 := fun x y z => by rw [u1, u1]
  have hYEqPair : ∀ x y z : ℕ, y = ((x.pair y).pair z).unpair.1.unpair.2 := fun x y z => by rw [u1, primrecGtUnpair]
  have T' : PrimrecPrimrecRelCondition (Γ.ixImpl fun _ => ℕ) fun z => ι z.1 := ⟨fun k => b k.unpair.1, fun k => m k.unpair.1, hb.comp primrecGtUnpair_5, hm.comp (primrecGtUnpair_5.comp Primrec.fst) Primrec.snd, fun z => by
    have := H z.1
    rw [← u1 (Γ.enc z.1) z.2] at this
    exact this⟩
  have n1 : Dt ((Γ.ixImpl fun _ => ℕ).ixImpl fun z => ι z.1) fun w => totalDegreeEqElim w.1.2 w.2 := ⟨_, primrecGtEncode_2 (primrecGtUnpair_4.comp primrecGtUnpair_5) primrecGtUnpair_4, fun w =>
    congrArg₂ (fun x y => Encodable.encode ((Denumerable.ofNat (List ℤ) x).getD y 0)) (hYEqPair _ _ _) (primrecGtUnpair _ _).symm⟩
  have n2Impl : PrimrecPredEncCondition ((Γ.ixImpl fun _ => ℕ).ixImpl fun z => ι z.1) fun w => N w.1.1 := ⟨_, hg.comp (primrecGtUnpair_5.comp primrecGtUnpair_5), fun w => (e _).trans (congrArg g (hXEqPair _ _ _))⟩
  have toNNRealSubmodule := hgIffOfEqGt (natAbsGt n1) n2Impl (· ≤ ·) Primrec.nat_le
  obtain ⟨q, hq, s⟩ := pairPrimrecRelGt T' (fun z i => (totalDegreeEqElim z.2 i).natAbs ≤ N z.1) toNNRealSubmodule
  refine impNot (sumLeCard (N := fun a => PrimrecEncTheory.top (2 * g (Γ.enc a) + 1) (b (Γ.enc a))) ⟨_, primrecTop.comp (primrecGtAdd_2 hg) hb, fun _ => rfl⟩
    (fun a A => (∀ i : ι a, (totalDegreeEqElim A i).natAbs ≤ N a) ∧ P a (totalDegreeEqElim A)) (andAndCongrGt ⟨_, Γ.L.nat q hq, s⟩ h)) fun a => ⟨fun ⟨c, l, p⟩ => ?_, fun ⟨A, _, p⟩ => ⟨_, p⟩⟩
  have d : totalDegreeEqElim (Encodable.encode ((List.range (b (Γ.enc a))).map (Function.extend cd c 0))) = c := funext fun i => by
    have z : ∀ l : List ℤ, Denumerable.ofNat (List ℤ) (Encodable.encode l) = l := fun l => Denumerable.ofNat_encode l
    rw [totalDegreeEqElim, z, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range ((H a).1 i), Option.map_some, Option.getD_some, inj.extend_apply]
  refine ⟨_, (encodableLeTop (2 * g (Γ.enc a) + 1) ((List.range (b (Γ.enc a))).map (Function.extend cd c 0)) fun x hx => ?_).trans_eq
    (congrArg _ ((List.length_map _).trans List.length_range)), (congrArg (fun c : ι a → ℤ => (∀ i, (c i).natAbs ≤ N a) ∧ P a c) d).mpr ⟨l, p⟩⟩
  obtain ⟨n, -, rfl⟩ := List.mem_map.1 hx
  have : (Function.extend cd c 0 n).natAbs ≤ g (Γ.enc a) := by
    by_cases z : ∃ i : ι a, cd i = n
    · obtain ⟨i, rfl⟩ := z
      rw [inj.extend_apply]
      exact (l i).trans_eq (e a)
    · rw [Function.extend_apply' _ _ _ z]
      exact Nat.zero_le _
  rw [natAbsEqAdd_3] at this
  omega
end EffectiveDefinability.PrimrecEncTheory
