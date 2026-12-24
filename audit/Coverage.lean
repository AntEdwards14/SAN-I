import SAN
#check SAN.Roles.positive_basis
#print axioms SAN.Roles.positive_basis
#check SAN.Roles.projected_iff
#print axioms SAN.Roles.projected_iff
#check SAN.Roles.group_geometry
#print axioms SAN.Roles.group_geometry
#check SAN.Roles.bestError_least
#print axioms SAN.Roles.bestError_least
#check SAN.Roles.ThreeTasks.proper_cost
#print axioms SAN.Roles.ThreeTasks.proper_cost
#check SAN.Roles.ThreeTasks.triple_cost
#print axioms SAN.Roles.ThreeTasks.triple_cost
#check SAN.Roles.ThreeTasks.violation
#print axioms SAN.Roles.ThreeTasks.violation
#check SAN.Roles.Cover.mass_iff
#print axioms SAN.Roles.Cover.mass_iff
#check SAN.Roles.Cover.threshold
#print axioms SAN.Roles.Cover.threshold
#check SAN.Roles.Cover.Graph.reversal
#print axioms SAN.Roles.Cover.Graph.reversal
#check SAN.Roles.Cover.Graph.common_iff
#print axioms SAN.Roles.Cover.Graph.common_iff
#check SAN.Roles.Cover.Graph.odd_cycle_error
#print axioms SAN.Roles.Cover.Graph.odd_cycle_error
#check SAN.Roles.Cover.increasing_gain
#print axioms SAN.Roles.Cover.increasing_gain
#check SAN.Roles.Cover.storage_switch
#print axioms SAN.Roles.Cover.storage_switch

-- Scalar trace step of the transfer example, conditional on the projection bounds.
theorem transfer_trace {a b t : ℝ} (hu : 1 - a ≤ t) (hv : 1 - b ≤ t)
    (htrace : a + b ≤ 1) : 1 / 2 ≤ t := by
  linarith
#print axioms transfer_trace
