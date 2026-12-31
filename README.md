<div align="center">

<a href="https://leakd.fr"><img src="assets/banner.png" alt="MoonVeil 2.x Deobfuscator, by Prostone" width="100%"></a>

<p>
<a href="https://leakd.fr"><img src="assets/badge-website.svg" alt="website: leakd.fr"></a>
<img src="assets/badge-author.svg" alt="made by Prostone">
<img src="assets/badge-discord.svg" alt="discord: prostone_hel">
<img src="assets/badge-language.svg" alt="language: Rust">
<img src="assets/badge-version.svg" alt="MoonVeil: 2.0 - 2.1">
<img src="assets/badge-lines.svg" alt="lines of code: 54,000+">
<img src="assets/badge-platform.svg" alt="platform: Linux | Windows">
</p>

### MoonVeil 2.x scripts, back to readable Luau

<img src="assets/icons/globe.svg" width="16" height="16" align="top" alt=""> [**leakd.fr**](https://leakd.fr) &emsp; <img src="assets/icons/download.svg" width="16" height="16" align="top" alt=""> [**Download**](https://github.com/prostone4/Moonveil-2.x-Deobfuscator/releases/latest) &emsp; <img src="assets/icons/bolt.svg" width="16" height="16" align="top" alt=""> [**How to use**](#how-to-use) &emsp; <img src="assets/icons/wrench.svg" width="16" height="16" align="top" alt=""> [**Build**](#build)

</div>

<img src="assets/divider.png" alt="" width="100%">

<a name="what-is-it"></a>

## <img src="assets/icons/info.svg" width="24" height="24" align="top" alt="">&nbsp; What is it?

**MoonVeil 2.x Deobfuscator** takes a Roblox script protected by MoonVeil and gives you clean, readable Luau.

Written in **Rust**. Everything runs on your machine.

<a name="supported"></a>

## <img src="assets/icons/unlock.svg" width="24" height="24" align="top" alt="">&nbsp; Supported

Supports **every MoonVeil 2.x VM**.

<a name="how-to-use"></a>

## <img src="assets/icons/bolt.svg" width="24" height="24" align="top" alt="">&nbsp; How to use

1. Download it from [**Releases**](https://github.com/prostone4/Moonveil-2.x-Deobfuscator/releases/latest) and unzip it.
2. Install [**luau**](https://github.com/luau-lang/luau/releases/latest) and add it to your `PATH`.
3. Run it on your script:

**Windows**

```powershell
.\moonveil.exe deobf script.lua -o clean.lua
```

**Linux**

```bash
./moonveil deobf script.lua -o clean.lua
```

| Option | |
|---|---|
| `-o out.lua` | output file (without it, the result is printed) |
| `--log log.json` | saves details about the run |

Linux needs Ubuntu 24.04, Debian 13 or newer.

<a name="build"></a>

## <img src="assets/icons/wrench.svg" width="24" height="24" align="top" alt="">&nbsp; Build

You need [**Rust**](https://rustup.rs).

```bash
cargo build --release
```

The program is in `target/release`.

<img src="assets/divider.png" alt="" width="100%">

<div align="center">

<img src="assets/logo.png" alt="Prostone" width="150">

## Made by Prostone

<img src="assets/icons/globe.svg" width="16" height="16" align="top" alt=""> [leakd.fr](https://leakd.fr) &emsp; <img src="assets/icons/chat.svg" width="16" height="16" align="top" alt=""> Discord: `prostone_hel`

<sub>Not affiliated with Roblox or MoonVeil.</sub>

</div>
