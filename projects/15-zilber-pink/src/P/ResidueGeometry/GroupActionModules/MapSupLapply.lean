module

public import P.ResidueGeometry.GroupActionModules.HlSupportedEqSpanSingle
public import P.ResidueGeometry.GroupActionModules.GroupWithZeroEqZeroOrUnit

@[expose] public section

open Filter Finsupp
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules
open RadialMetricAction ArithmeticProofFramework.ResidueGeometry
variable {p m : ℕ}

def zMod_123 (G : subringInProof_5 p m) : subringInProof_5 p m :=
  G.map (supportEqAlgebraMap p m (2 * · + 1) - supportEqAlgebraMap p m (2 * ·)) ⊔ G.map ((p : ZMod (p ^ (m + 1))) • supportEqAlgebraMap p m (2 * ·))

theorem zModIdentity_130 (G G' : subringInProof_5 p m) : zMod_123 (G ⊔ G') = zMod_123 G ⊔ zMod_123 G' := by
  simp only [zMod_123, Submodule.map_sup, sup_sup_sup_comm]

private theorem subringMembership_92 {r : ℕ → ℕ} {S : Set ℕ} (h : ∀ l, r l ∈ S) (y : VectorModPow p m) :
    supportEqAlgebraMap p m r y ∈ subringInProof_85 p m S :=
  valueEqZero_135.2 fun _ hl => Finsupp.mapDomain_of_notMem_range _ _ fun ⟨k, hk⟩ => hl (hk ▸ h k)

def zMod_33 (y : VectorModPow p m) : VectorModPow p m →ₗ[ZMod (p ^ (m + 1))] VectorModPow p m :=
  (Finsupp.lapply 0).smulRight (supportEqAlgebraMap p m (2 * · + 1) y) +
    (Finsupp.lapply 1).smulRight (supportEqAlgebraMap p m (2 * ·) y)

theorem zModEqAdd_10 (y v : VectorModPow p m) :
    zMod_33 y v = v 0 • supportEqAlgebraMap p m (2 * · + 1) y + v 1 • supportEqAlgebraMap p m (2 * ·) y := rfl

theorem zModIdentity_184 (y : VectorModPow p m) : (primrecGtUnpair_2 0 0 1 (-1)).map (zMod_33 y) = zMod_123 (aevalIdentity_2 y) := by
  simp only [primrecGtUnpair_2, zMod_123, Submodule.map_sup, Submodule.map_span, Set.image_singleton]
  congr 3 <;> simp [zModEqAdd_10, Finsupp.single_apply, sub_eq_add_neg]

theorem zModGt_61 (y : VectorModPow p m) :
    SubalgebraEndIdemSupportIdentityData (zMod_33 y) (Finsupp.single (0 : ℕ) (1 : ℤ)) fun l => (l % 2 : ℕ) := by
  rintro (_ | _ | l) <;> simp [zModEqAdd_10, Finsupp.single_apply] <;>
    exact subringMembership_92 (fun _ => by simp <;> omega) _

variable [Fact p.Prime] {Ω : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} {κ : ℝ} {X : SubfieldActSubgroupZModModulesData m Ω κ}

namespace SubfieldActSubgroupZModModulesData.submoduleInProof_72

theorem zModGt_49 {G : subringInProof_5 p m} (hG : G.FG) : X.submoduleInProof_72 (fun l => (l % 2 : ℕ)) (zMod_123 G) := by
  induction G, hG using Submodule.fg_induction with
  | singleton y =>
    have := (submoduleInProof_72.submoduleInProof_207 (B := primrecGtUnpair_2 0 0 1 (-1))
      ((Submodule.fg_span_singleton _).sup (Submodule.fg_span_singleton _))
      (X.subringConditionFinsupp_2 (Nat.zero_le m) zero_ne_one isUnit_one.neg)).map (zModGt_61 y)
    rwa [zModIdentity_184] at this
  | sup _ _ _ _ h h' => rw [zModIdentity_130]; exact h.submoduleEqTop h'

theorem zModGt_62 {w : ℕ → ℤ} {G : subringInProof_5 p m} (h : X.submoduleInProof_72 w G) :
    X.submoduleInProof_72 (fun l => w (l / 2)) (zMod_123 G) := by
  unfold zMod_123
  have g : ∀ r : ℕ → ℕ, (∀ l, r l / 2 = l) → SubalgebraEndIdemSupportIdentityData (supportEqAlgebraMap p m r) w fun l => w (l / 2) :=
    fun r hr => submoduleInProof_259 fun l => congrArg w (hr l)
  exact (h.map ((g _ fun _ => by omega).intermediateFieldGt (g _ fun _ => by omega))).submoduleEqTop
    (h.map ((g _ fun _ => by omega).smul _))

theorem polynomialIdentity_2 {G : subringInProof_5 p m} (h : X.submoduleInProof_72 Nat.cast G) :
    X.submoduleInProof_72 Nat.cast
      (G.map (supportEqAlgebraMap p m (· + 1) - LinearMap.id) ⊔
        G.map ((p : ZMod (p ^ (m + 1))) • LinearMap.id)) := by
  have := ((zModGt_49 (X := X) h.1).add (zModGt_62 h)).map
    (submoduleInProof_259 (w' := Nat.cast) (r := fun l => l / 2 + l % 2) fun _ => by
      simp only [Pi.add_apply]; omega)
  have e : supportEqAlgebraMap p m (fun l => l / 2 + l % 2) ∘ₗ supportEqAlgebraMap p m (2 * ·) = LinearMap.id :=
    linearMapIdentity_6 fun l => by omega
  have e' : supportEqAlgebraMap p m (fun l => l / 2 + l % 2) ∘ₗ supportEqAlgebraMap p m (2 * · + 1) = supportEqAlgebraMap p m (· + 1) := by
    rw [finsuppLmapDomainCompEq]; congr 1; funext l; simp only [Function.comp_apply]; omega
  rwa [zMod_123, Submodule.map_sup, ← Submodule.map_comp, ← Submodule.map_comp, LinearMap.comp_sub,
    LinearMap.comp_smul, e, e'] at this
end SubfieldActSubgroupZModModulesData.submoduleInProof_72
end ArithmeticProofFramework.PrimePowerModules
