import Lake
open Lake DSL

package Game where
  moreLeanArgs := #[
    "-Dtactic.hygienic=false",
    "-Dlinter.unusedVariables.funArgs=false",
    "-Dlinter.tacticAnalysis.introMerge=false",
    "-Dtrace.debug=false"
  ]
  moreServerOptions := #[
    ⟨`tactic.hygienic, false⟩,
    ⟨`linter.unusedVariables.funArgs, true⟩,
    ⟨`linter.tacticAnalysis.introMerge, false⟩,
    ⟨`trace.debug, true⟩
  ]

@[default_target]
lean_lib Game where
  needs := #[`@GameServer/GameServer]

require GameServer from git
  "https://github.com/leanprover-community/lean4game.git" @ "v4.36.0" / "server" / "lean"

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "v4.36.0"

require checkdecls from git
  "https://github.com/PatrickMassot/checkdecls.git"
