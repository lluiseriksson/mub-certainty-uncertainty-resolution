import Lake
open Lake DSL

package mub_certainty where
  leanOptions := #[⟨`warningAsError, true⟩]

@[default_target]
lean_lib MubCertainty where
  roots := #[`MubCertainty.Main, `MubCertainty.AuditAxioms]
