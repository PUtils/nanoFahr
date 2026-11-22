# The logos, and where they go

One family of marks, one style, in every repository of the Fahr family: Fahr's forward-leaning F, with each project's sign in its open
corner. Indigo `#3F3FD1`, and `#8B8BFF` in dark mode, which each SVG switches to by itself.

| Mark | Project | Repository, and where its logos live |
|---|---|---|
| `fahr` | Fahr, the language | Fahr, `docs/logo/` |
| `nanofahr` (an `n`) | nanoFahr, the VM | nanoFahr, `docs/logo/` |
| `microfahr` (a `µ`) | microFahr | microFahr, `docs/logo/` |
| `fahrgpu` (a chip) | FahrGPU | nanoFahr, `docs/logo/` |
| `fahr-prover` (a check mark) | The Fahr prover | nanoFahr, `docs/logo/` |
| `fahrdraw` (an eye) | fahrdraw | fahrdraw, `docs/logo/` |

Each repository's `docs/logo/` holds, for each of its marks, `NAME.svg` (the mark with the name), `NAME-mark.svg` (the mark alone),
and one `social.png`, the 1280×640 card to upload as the repository's social preview.

## Where each goes

- **A repository's README** opens with its full logo, at height 64, in place of a title:

  ```
  <h1><img src="docs/logo/nanofahr.svg" alt="nanoFahr" height="64"></h1>
  ```

- **Every other page** opens with the mark of the project it is about, at height 32, before its title, in place of `# Title`:

  ```
  <h1><img src="../logo/fahrgpu-mark.svg" alt="" height="32"> Graphics and GPU compute: FahrGPU</h1>
  ```

  The path is relative to the page, so it shows on GitHub. The mark's `alt` is empty, since the title says what the page is.
- **Which mark:** a page about FahrGPU (`hol/gpu/`, `docs/design/graphics.md`) has FahrGPU's; one about the prover (`prover/`,
  `docs/design/prover.md`, `docs/design/certificates.md`) has the prover's; every other page has its
  repository's.
- **Generated pages** carry the same header from the tool that writes them: microFahr's `docs/internals` from
  `tools/gen_internals.py`, and the prover's rendered proof pages from `prover/fpRender.sml`, with the prover's mark inline at the
  same height.

[`tools/logo_headers.py`](../../tools/logo_headers.py) puts the header on every page of a repository that lacks it, by these rules,
and with `--check` lists the pages without one:

```
python3 tools/logo_headers.py PATH/TO/REPOSITORY
```
