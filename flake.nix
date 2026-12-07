{
  description = "Almost-linear Bellman-Ford: pinned helpers for the proof toolchain and the paper";

  inputs.nixpkgs.url = "github:NixOS/nixpkgs/nixpkgs-unstable";

  outputs = { self, nixpkgs }:
    let
      systems = [ "aarch64-darwin" "x86_64-darwin" "aarch64-linux" "x86_64-linux" ];
      forAllSystems = f: nixpkgs.lib.genAttrs systems (system: f nixpkgs.legacyPackages.${system});
    in
    {
      packages = forAllSystems (pkgs: {
        # Isabelle2022 bundles veriT 2021.06.2-rmx for x86-64 only on macOS.
        # nixpkgs builds the same release natively for every platform above.
        verit = pkgs.verit;
        # LaTeX for the paper (paper/build.sh): Libertine fonts, biblatex with biber.
        tex = pkgs.texliveSmall.withPackages (ps: with ps; [
          latexmk biblatex biber csquotes cleveref booktabs microtype xcolor mathtools
          libertine newtx inconsolata fontaxes mweights kastrup parskip xurl
          algorithm2e ifoddpage relsize pgf
        ]);
      });
    };
}
