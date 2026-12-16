module

public import P.VojtaSharpForm.JacobianHeightDescent.OpenImmersionRestriction2

@[expose] public section

namespace Arithmetic.V.SharpForm

open Fintype (card)

private def arithmeticInProof_371 {μ S : Type} [DecidableEq μ] [Zero S] [One S] (T : Finset μ) : μ → S :=
  fun m => if m ∈ T then 1 else 0

private theorem sumEqProd_4 {G ι : Type} [CommGroup G] (a : G) (s : Finset ι) (f : ι → ℤ) :
    a ^ (∑ i ∈ s, f i) = ∏ i ∈ s, a ^ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, zpow_add, ih]

private theorem detEqOne_12 {G μ : Type} [CommGroup G] [Fintype μ] [DecidableEq μ]
    (r : μ → G) (A : Matrix μ μ ℤ) (mulLeAdd : ∀ j, ∏ k, r k ^ A j k = 1) (m : μ) :
    r m ^ A.det = 1 := by
  have honeImpl : r m ^ A.det = ∏ k, r k ^ ((A.adjugate * A) m k) := by
    rw [Matrix.adjugate_mul, Finset.prod_eq_single m]
    · simp
    · intro k _ hk
      simp [Matrix.one_apply_ne' hk]
    · simp
  calc r m ^ A.det = ∏ k, r k ^ ((A.adjugate * A) m k) := honeImpl
    _ = ∏ k, ∏ j, (r k ^ A j k) ^ A.adjugate m j := by
        refine Finset.prod_congr rfl fun k _ => ?_
        rw [Matrix.mul_apply, sumEqProd_4]
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [← zpow_mul, mul_comm]
    _ = ∏ j, ∏ k, (r k ^ A j k) ^ A.adjugate m j := Finset.prod_comm
    _ = ∏ j, (∏ k, r k ^ A j k) ^ A.adjugate m j :=
        Finset.prod_congr rfl fun j _ => Finset.prod_zpow _ _ _
    _ = 1 := by simp [mulLeAdd]

private theorem prodEqOne_6 {G μ : Type} [CommGroup G] [Fintype μ] [DecidableEq μ]
    (r : μ → G) (T : Finset μ) (hT : ∏ m ∈ T, r m = 1) :
    ∏ k, r k ^ (arithmeticInProof_371 T k : ℤ) = 1 := by
  calc ∏ k, r k ^ (arithmeticInProof_371 T k : ℤ) = ∏ k, if k ∈ T then r k else 1 :=
        Finset.prod_congr rfl fun k _ => by
          simp only [arithmeticInProof_371]
          split_ifs <;> simp
    _ = 1 := by rw [Fintype.prod_ite_mem, hT]

private theorem zModMemLinearIndependent {μ : Type} [Finite μ] (s : Set (μ → ZMod 2))
    (hs : Submodule.span (ZMod 2) s = ⊤) :
    ∃ v : μ → μ → ZMod 2, (∀ i, v i ∈ s) ∧ LinearIndependent (ZMod 2) v := by
  classical
  have := Fintype.ofFinite μ
  obtain ⟨b, hbs, hspanImpl, hli⟩ := exists_linearIndependent (ZMod 2) s
  have hcard : Fintype.card b = card μ := by
    have h := finrank_span_set_eq_card (R := ZMod 2) (s := b) hli
    rw [hspanImpl, hs, finrank_top, Module.finrank_fintype_fun_eq_card, Set.toFinset_card] at h
    exact h.symm
  let e : μ ≃ b := Fintype.equivOfCardEq hcard.symm
  exact ⟨fun i => (e i : μ → ZMod 2), fun i => hbs (e i).2, hli.comp e e.injective⟩

private theorem zModNeCard {G μ : Type} [CommGroup G] [Fintype μ]
    (r : μ → G) : (∃ c : μ → ZMod 2, c ≠ 0 ∧ ∀ T : Finset μ, ∏ m ∈ T, r m = 1 →
      ∑ m ∈ T, c m = 0) ∨ ∃ d : ℕ, 0 < d ∧ d ≤ (card μ).factorial ∧ ∀ m, r m ^ d = 1 := by
  classical
  set s : Set (μ → ZMod 2) := {w | ∃ T : Finset μ, ∏ m ∈ T, r m = 1 ∧ w = arithmeticInProof_371 T}
  by_cases hs : Submodule.span (ZMod 2) s = ⊤
  · right
    obtain ⟨v, hvs, hli⟩ := zModMemLinearIndependent s hs
    choose T hT hvT using hvs
    let A : Matrix μ μ ℤ := Matrix.of fun i j => arithmeticInProof_371 (T i) j
    have hmapImpl : (Int.castRingHom (ZMod 2)).mapMatrix A = Matrix.of v := by
      ext i j
      simp only [A, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, hvT i,
        arithmeticInProof_371]
      split_ifs <;> simp
    have hZModEqDet : ((A.det : ℤ) : ZMod 2) ≠ 0 := by
      have hu : IsUnit (Matrix.of v) := Matrix.linearIndependent_rows_iff_isUnit.1 hli
      rw [← eq_intCast (Int.castRingHom (ZMod 2)), RingHom.map_det, hmapImpl]
      exact ((Matrix.isUnit_iff_isUnit_det _).1 hu).ne_zero
    have hdetImpl : A.det ≠ 0 := fun h => hZModEqDet (by rw [h, Int.cast_zero])
    refine ⟨A.det.natAbs, Int.natAbs_pos.2 hdetImpl, ?_, fun m => ?_⟩
    · have hle := Matrix.det_le (A := A) (abv := AbsoluteValue.abs) (x := (1 : ℤ))
        fun i j => by
          simp only [A, Matrix.of_apply, arithmeticInProof_371, AbsoluteValue.abs_apply]
          split_ifs <;> simp
      simp only [AbsoluteValue.abs_apply, one_pow, nsmul_eq_mul, mul_one] at hle
      rw [← Int.natCast_natAbs] at hle
      exact_mod_cast hle
    · have h := detEqOne_12 r A (fun j => prodEqOne_6 r (T j) (hT j)) m
      rcases Int.natAbs_eq A.det with he | he
      · rwa [he, zpow_natCast] at h
      · rwa [he, zpow_neg, inv_eq_one, zpow_natCast] at h
  · left
    obtain ⟨f, rEqZero, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hs)
    refine ⟨fun i => f fun j => if i = j then 1 else 0, fun hc => rEqZero ?_, fun T hT => ?_⟩
    · refine LinearMap.ext fun x => ?_
      rw [LinearMap.pi_apply_eq_sum_univ f x]
      simp [fun i => congrFun hc i]
    · have hmem : (arithmeticInProof_371 T : μ → ZMod 2) ∈ LinearMap.ker f :=
        hle (Submodule.subset_span ⟨T, hT, rfl⟩)
      rw [LinearMap.mem_ker, LinearMap.pi_apply_eq_sum_univ f] at hmem
      simpa [arithmeticInProof_371] using hmem

theorem isFractionRingInjective : IsDomainCardCondition := by
  intro R μ _ _ _ x y hx hy hxy
  classical
  have hinj := IsFractionRing.injective R (FractionRing R)
  have hNeInProof : ∀ {a : R}, a ≠ 0 → algebraMap R (FractionRing R) a ≠ 0 := fun ha =>
    (map_ne_zero_iff _ hinj).2 ha
  let r : μ → (FractionRing R)ˣ := fun m =>
    Units.mk0 (algebraMap R (FractionRing R) (x m) / algebraMap R (FractionRing R) (y m))
    (div_ne_zero (hNeInProof (hx m)) (hNeInProof (hy m)))
  have hprodImpl : ∀ T : Finset μ, ∏ m ∈ T, x m = ∏ m ∈ T, y m → ∏ m ∈ T, r m = 1 := by
    intro T hT
    ext
    simp only [r, Units.coe_prod, Units.val_mk0, Finset.prod_div_distrib, ← map_prod, hT,
      Units.val_one]
    exact div_self (hNeInProof (Finset.prod_ne_zero_iff.2 fun m _ => hy m))
  obtain ⟨m₀, hm₀⟩ := Function.ne_iff.1 hxy
  have hr₀ : r m₀ ≠ 1 := by
    intro h
    have h' := congrArg Units.val h
    simp only [r, Units.val_mk0, Units.val_one] at h'
    exact hm₀ (hinj ((div_eq_one_iff_eq (hNeInProof (hy m₀))).1 h'))
  have hfactImpl : 1 ≤ (card μ).factorial := Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero _)
  rcases zModNeCard r with ⟨c, hc0, hc⟩ | ⟨d, hd0Impl, hdle, hd⟩
  · refine ⟨2, fun m => (c m).val, by omega, fun m => ZMod.val_lt _, fun hu => hc0 ?_, ?_⟩
    · ext m
      exact (ZMod.val_eq_zero _).1 (congrFun hu m)
    · intro T hT
      rw [← CharP.cast_eq_zero_iff (ZMod 2) 2, Nat.cast_sum]
      simpa only [ZMod.natCast_zmod_val] using hc T (hprodImpl T hT)
  · have hmem : ∀ m, r m ∈ rootsOfUnity d (FractionRing R) := fun m =>
      (mem_rootsOfUnity d (r m)).2 (hd m)
    have : NeZero d := ⟨hd0Impl.ne'⟩
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := rootsOfUnity d (FractionRing R))
    have hpowImpl : ∀ m, ∃ k, k < orderOf g ∧ g ^ k = ⟨r m, hmem m⟩ := by
      intro m
      obtain ⟨k, hk, hk'⟩ :=
        Finset.mem_image.1 (mem_zpowers_iff_mem_range_orderOf.1 (hg ⟨r m, hmem m⟩))
      exact ⟨k, Finset.mem_range.1 hk, hk'⟩
    choose u hul hugImpl using hpowImpl
    have hcoe : ∀ m, (g : (FractionRing R)ˣ) ^ u m = r m := fun m => by
      rw [← Subgroup.coe_pow, hugImpl m]
    refine ⟨orderOf g, u, ?_, hul, fun hu => hr₀ ?_, fun T hT => ?_⟩
    · have h1 := orderOf_le_card (x := g)
      have h2 := card_rootsOfUnity (FractionRing R) d
      omega
    · rw [← hcoe m₀, congrFun hu m₀]
      simp
    · rw [← Subgroup.orderOf_coe]
      apply orderOf_dvd_of_pow_eq_one
      rw [← Finset.prod_pow_eq_pow_sum]
      simpa only [hcoe] using hprodImpl T hT

end Arithmetic.V.SharpForm
