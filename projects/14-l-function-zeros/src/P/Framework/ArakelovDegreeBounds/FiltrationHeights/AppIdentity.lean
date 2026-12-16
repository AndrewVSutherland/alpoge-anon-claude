module

public import P.Framework.ArakelovDegreeBounds.FiltrationHeights.SubBound
public import P.Framework.ArakelovDegreeBounds.FiltrationHeights.AppEqRel

@[expose] public section

open Filter Topology
noncomputable section
namespace ArithmeticProofFramework.BasisTensorProductTheory
open RealValuedLattice SubmoduleSystem FiniteMassSubmoduleSystem
open OrderDual (ofDual toDual)
universe u

@[reducible] private def ofDualNegAdd (L : Type*) [Lattice L] [RealValuedLattice L] : RealValuedLattice Lᵒᵈ where
  val a := -val (ofDual a)
  val_sup_add_val_inf a b := by
    rw [← neg_add, ← neg_add, ← RealValuedLattice.val_sup_add_val_inf (ofDual a), add_comm]; rfl
  strict a b h := neg_lt_neg (RealValuedLattice.strict (show ofDual b < ofDual a from h))
  up a ha := fun ⟨m, hm⟩ =>
    let ⟨c, hc, ht⟩ := RealValuedLattice.down (fun n => ofDual (a n)) (fun _ _ h => ha h)
      ⟨-m, by rintro _ ⟨n, rfl⟩; exact neg_le.1 (hm ⟨n, rfl⟩)⟩
    ⟨toDual c, hc, ht.neg⟩
  down a ha := fun ⟨m, hm⟩ =>
    let ⟨c, hc, ht⟩ := RealValuedLattice.up (fun n => ofDual (a n)) (fun _ _ h => ha h)
      ⟨-m, by rintro _ ⟨n, rfl⟩; exact le_neg.1 (hm ⟨n, rfl⟩)⟩
    ⟨toDual c, hc, ht.neg⟩

section Lattice
variable {L L' : Type*} [Lattice L] [RealValuedLattice L] [Lattice L'] [RealValuedLattice L'] {P : L → L' → Prop}

theorem existsDenseOneDivPosOfNat (iso : ∀ {a a' b b'}, P a a' → P b b' → rankDistance a' b' = rankDistance a b)
    (dense : ∀ a, a ∈ isAlgClosedIsLocalRing {b | ∃ b', P b b'}) (a : L) :
    ∃ c : L', ∀ x x', P x x' → rankDistance c x' ≤ rankDistance a x := by
  choose b hb hd using fun n : ℕ => dense a (1 / ((n : ℝ) + 1)) (by positivity)
  choose b' hP using hb
  have hda : Tendsto (fun n => rankDistance a (b n)) atTop (𝓝 0) :=
    squeeze_zero (fun _ => RealValuedLattice.valueNonneg_8 _ _) (fun n => (hd n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨c, hc⟩ := RealValuedLattice.existsLimSig b' fun ε hε => by
    obtain ⟨k, hk⟩ := eventually_atTop.1 (hda.eventually (gt_mem_nhds (half_pos hε)))
    refine ⟨k, fun m hm n hn => ?_⟩
    rw [iso (hP m) (hP n)]
    linarith [RealValuedLattice.relBound_4 (b m) a (b n), RealValuedLattice.supCommInfCommEq (b m) a, hk m hm, hk n hn]
  refine ⟨c, fun x x' hx => ge_of_tendsto' (f := fun n => rankDistance (b' n) c + rankDistance a (b n) + rankDistance a x)
    (by simpa using (hc.add hda).add_const (rankDistance a x)) fun n => ?_⟩
  linarith [RealValuedLattice.relBound_4 c (b' n) x', RealValuedLattice.relBound_4 (b n) a x, RealValuedLattice.supCommInfCommEq c (b' n),
    RealValuedLattice.supCommInfCommEq (b n) a, iso (hP n) hx]

theorem existsLatticeHom (val_eq : ∀ {a a'}, P a a' → val a' = val a)
    (sup : ∀ {a a' b b'}, P a a' → P b b' → P (a ⊔ b) (a' ⊔ b'))
    (dense : ∀ a, a ∈ isAlgClosedIsLocalRing {b | ∃ b', P b b'}) :
    ∃ f : LatticeHom L L', (∀ a a', P a a' → f a = a') ∧ ∀ a, val (f a) = val a := by
  let _ := ofDualNegAdd L
  let _ := ofDualNegAdd L'
  obtain ⟨f, hfP, hfv, uniformPoints_273⟩ := RealValuedLattice.appEqRel (L := Lᵒᵈ) (L' := L'ᵒᵈ)
    (P := fun a a' => P (ofDual a) (ofDual a')) (fun h => congrArg Neg.neg (val_eq h))
    sup fun a ε hε => by
      obtain ⟨b, ⟨b', hb⟩, h⟩ := dense (ofDual a) ε hε
      exact ⟨toDual b, ⟨toDual b', hb⟩, (neg_sub_neg _ _).trans_lt h⟩
  let g : SupHom L L' := ⟨fun a => ofDual (f (toDual a)), fun a b => uniformPoints_273 (toDual a) (toDual b)⟩
  have hvImpl : ∀ a, val (g a) = val a := fun a => neg_inj.1 (hfv (toDual a))
  refine ⟨⟨g, fun a b => RealValuedLattice.aEqB_3
    (le_inf (OrderHomClass.mono g inf_le_left) (OrderHomClass.mono g inf_le_right)) ?_⟩,
    fun a a' h => congrArg ofDual (hfP _ _ h), hvImpl⟩
  show val (g a ⊓ g b) ≤ val (g (a ⊓ b))
  linarith [RealValuedLattice.val_sup_add_val_inf (g a) (g b), RealValuedLattice.val_sup_add_val_inf a b, hvImpl a, hvImpl b, hvImpl (a ⊔ b), hvImpl (a ⊓ b),
    congrArg (val (L := L')) (SupHomClass.map_sup g a b)]
end Lattice

variable {R : Type} [CommRing R] {N N' : FiniteMassSubmoduleSystem.{u} R}

theorem comapSubmoduleEqSub_2 {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (B : N.Sub κ) :
    rank (B.comap t : N.Sub ι) =
      rank (⊤ : N.Sub ι) + rank B - rank ((⊤ : N.Sub ι).map t ⊔ B : N.Sub κ) := by
  have h1 := FiniteMassSubmoduleSystem.rank_eq_rank_map_add_rank_inf_ker t (B.comap t : N.Sub ι)
  have h2 := FiniteMassSubmoduleSystem.rank_eq_rank_map_add_rank_inf_ker t (⊤ : N.Sub ι)
  rw [SubmoduleSystem.Sub.comapSubmoduleEqSub, inf_of_le_right (SubmoduleSystem.Sub.monotoneSetoid t bot_le)] at h1
  rw [top_inf_eq] at h2
  linarith [FiniteMassSubmoduleSystem.rank_sup_add_rank_inf ((⊤ : N.Sub ι).map t) B]

theorem appIdentity_31 {P : ∀ (ι : Type) [Fintype ι], N.Sub ι → N'.Sub ι → Prop}
    (relIdentity_11 : ∀ {ι} [Fintype ι] {A A'}, P ι A A' → rank A' = rank A) (top : ∀ ι [Fintype ι], P ι ⊤ ⊤)
    (sup : ∀ {ι} [Fintype ι] {A A' B B'}, P ι A A' → P ι B B' → P ι (A ⊔ B) (A' ⊔ B'))
    (map : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) {A A'},
      P ι A A' → P κ (A.map t) (A'.map t))
    (dense : ∀ ι [Fintype ι] (A : N.Sub ι), A ∈ isAlgClosedIsLocalRing {B | ∃ B', P ι B B'}) :
    ∃ χ : N.toSubmoduleSystem.Hom N'.toSubmoduleSystem, SubAppCondition χ ∧ ∀ ι [Fintype ι] A A', P ι A A' → χ.app ι A = A' := by
  have key : ∀ (ι : Type) [Fintype ι], ∃ f : BoundedLatticeHom (N.Sub ι) (N'.Sub ι),
      (∀ A A', P ι A A' → f A = A') ∧ ∀ A, val (f A) = val A := fun ι _ =>
    let ⟨f, hP, hvImpl⟩ := existsLatticeHom (P := P ι) (fun h => by simpa [subCardEq] using relIdentity_11 h)
      sup (dense ι)
    ⟨⟨f, hP _ _ (top ι), CompleteRankLattice.aEqBot ((hvImpl ⊥).trans ((subCardEq _).trans FiniteMassSubmoduleSystem.rank_bot)).le⟩,
      hP, hvImpl⟩
  choose F hP hvImpl using key
  have hlg : ∀ (ι : Type) [Fintype ι] A, rank (F ι A) = rank A := fun ι _ A => by
    simpa [subCardEq] using hvImpl ι A
  have hmapImpl : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (A : N.Sub ι),
      F κ (A.map t) = (F ι A).map t := fun t => RealValuedLattice.leAntisymmLeOfForallPosLeAddEq (dense _)
    (fun A B => (RealValuedLattice.subBound_4 (OrderHomClass.mono _) (hvImpl _) _ _).trans (FiniteMassSubmoduleSystem.subBound_7 t A B))
    (fun A B => (FiniteMassSubmoduleSystem.subBound_7 t _ _).trans (RealValuedLattice.subBound_4 (OrderHomClass.mono _) (hvImpl _) A B))
    fun A ⟨A', h⟩ => by rw [hP _ A A' h, hP _ _ _ (map t h)]
  have hcomap : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (B : N.Sub κ),
      F ι (B.comap t) = (F κ B).comap t := fun t B => by
    refine FiniteMassSubmoduleSystem.aEqB_4 ((SubmoduleSystem.Sub.aLeComapSubmodule t _).trans ?_) (le_of_eq ?_)
    · rw [← hmapImpl]; exact SubmoduleSystem.Sub.monotoneSetoid t (OrderHomClass.mono _ (SubmoduleSystem.Sub.comapSubmoduleLeB t B))
    · rw [hlg, comapSubmoduleEqSub_2, comapSubmoduleEqSub_2, ← hlg _ B, ← hlg _ ⊤, ← hlg _ (_ ⊔ B), SupHomClass.map_sup, hmapImpl,
      TopHomClass.map_top]
  exact ⟨⟨F, hmapImpl, hcomap⟩, hlg, hP⟩

end ArithmeticProofFramework.BasisTensorProductTheory
